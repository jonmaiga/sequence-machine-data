import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C011
import Seq.B000.C038
import Seq.Opaque.C001
import Seq.Opaque.C003
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021300: Decimal expansion of 1/296.

The programs for A021300, the canonical program `A021300.P16388191353303328427` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021300 has offset 0).

The definition of A021300 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021300.anchor (n : ℕ) : A021300 n = ((10 ^ (n + 1) / 296 % 10 : ℕ) : ℤ)` in `Proof.A021.A021300`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021300.P3377903375162341903

`ogf((3x^2+3x^3+7x^4+5x^5)/(1-x^3))`
-/

namespace A021300.P3377903375162341903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 3, 7, 5] [1, 0, 0, -1] n

end

end A021300.P3377903375162341903

namespace A021300

/-- `ogf((3x^2+3x^3+7x^4+5x^5)/(1-x^3))` -/
def P3377903375162341903.Spec : Prop :=
  ∀ n, P3377903375162341903.a n = A021300 n

/-- Found by the tactic `generating_function`. -/
theorem P3377903375162341903.correct : P3377903375162341903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021300, Nat.add_sub_cancel, A021300.P3377903375162341903.a, A021300.P16388191353303328427.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021300

/-! ## A021300.P16388191353303328427

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=3, a(4)=7, a(5)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021300

/-- `a(n-3)` -/
def P16388191353303328427.Spec : Prop :=
  ∀ n, (P16388191353303328427.a n : ℤ) = A021300 n

theorem P16388191353303328427.correct : P16388191353303328427.Spec := by
  intro n
  simp only [A021300]

end A021300

/-!
# A021301: Decimal expansion of 1/297.

The programs for A021301, the canonical program `A021301.P9904923170792516356` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021301 has offset 0).

The definition of A021301 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021301.anchor (n : ℕ) : A021301 n = ((10 ^ (n + 1) / 297 % 10 : ℕ) : ℤ)` in `Proof.A021.A021301`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021301.P1477872294893817031

`ogf((3x^2+3x^3+6x^4+7x^5)/(1-x^6))`
-/

namespace A021301.P1477872294893817031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 3, 6, 7] [1, 0, 0, 0, 0, 0, -1] n

end

end A021301.P1477872294893817031

namespace A021301

/-- `ogf((3x^2+3x^3+6x^4+7x^5)/(1-x^6))` -/
def P1477872294893817031.Spec : Prop :=
  ∀ n, P1477872294893817031.a n = A021301 n

/-- Found by the tactic `generating_function`. -/
theorem P1477872294893817031.correct : P1477872294893817031.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021301, Nat.add_sub_cancel, A021301.P1477872294893817031.a, A021301.P9904923170792516356.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021301

/-! ## A021301.P9904923170792516356

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=3, a(4)=6, a(5)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021301

/-- `a(n-6)` -/
def P9904923170792516356.Spec : Prop :=
  ∀ n, (P9904923170792516356.a n : ℤ) = A021301 n

theorem P9904923170792516356.correct : P9904923170792516356.Spec := by
  intro n
  simp only [A021301]

end A021301

/-!
# A021304: Expansion of 1/((1-x)(1-2x)(1-9x)(1-12x)).

The programs for A021304, the canonical program `A021304.P4544040288360977447` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021304 has offset 0).

The definition of A021304 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+173x^2-366x^3+216x^4))` (program `A021304.P4544040288360977447`, by `A021304.P4544040288360977447.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021304.P4544040288360977447

`ogf(1/(1-24x+173x^2-366x^3+216x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021304

/-- `ogf(1/(1-24x+173x^2-366x^3+216x^4))` -/
def P4544040288360977447.Spec : Prop :=
  ∀ n, P4544040288360977447.a n = A021304 n

theorem P4544040288360977447.correct : P4544040288360977447.Spec := by
  intro n
  simp only [A021304]

end A021304

/-! ## A021304.P18162717306364774476

`∑[A016324(n)]`
-/

namespace A021304.P18162717306364774476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021304.P18162717306364774476

namespace A021304

/-- `∑[A016324(n)]` -/
def P18162717306364774476.Spec : Prop :=
  ∀ n, P18162717306364774476.a n = A021304 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18162717306364774476.correct : P18162717306364774476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021304, Nat.add_sub_cancel, A021304.P18162717306364774476.f1, A021304.P18162717306364774476.a, A021304.P4544040288360977447.a, A016324, A016324.P13160395799458971181.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 173, -366, 216] [1] [1, -24, 173, -366, 216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 150, -216] [1] [1, -23, 150, -216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021304

/-! ## A021304.P4928401001142445971

`A016263(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021304.P4928401001142445971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016263 n + 2 * a (n - 1)

end

end A021304.P4928401001142445971

namespace A021304

/-- `A016263(n)+2*a(n-1)` -/
def P4928401001142445971.Spec : Prop :=
  ∀ n, P4928401001142445971.a n = A021304 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4928401001142445971.correct : P4928401001142445971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021304] [A021304.P4928401001142445971.a, A021304.P4544040288360977447.a] [A016263, A016263.P7684716094559499683.a]

end A021304

/-! ## A021304.P9191660595037433532

`A016207(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021304.P9191660595037433532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016207 n + 9 * a (n - 1)

end

end A021304.P9191660595037433532

namespace A021304

/-- `A016207(n)+9*a(n-1)` -/
def P9191660595037433532.Spec : Prop :=
  ∀ n, P9191660595037433532.a n = A021304 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9191660595037433532.correct : P9191660595037433532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021304] [A021304.P9191660595037433532.a, A021304.P4544040288360977447.a] [A016207, A016207.P7933709714898111587.a]

end A021304

/-! ## A021304.P13597878665953491008

`A016204(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021304.P13597878665953491008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016204 n + 12 * a (n - 1)

end

end A021304.P13597878665953491008

namespace A021304

/-- `A016204(n)+12*a(n-1)` -/
def P13597878665953491008.Spec : Prop :=
  ∀ n, P13597878665953491008.a n = A021304 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13597878665953491008.correct : P13597878665953491008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021304] [A021304.P13597878665953491008.a, A021304.P4544040288360977447.a] [A016204, A016204.P13434533595164248605.a]

end A021304

/-! ## A021304.P16534840424835525100

`2*A021214(n)-A021194(n)`
-/

namespace A021304.P16534840424835525100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021214 n - A021194 n

end

end A021304.P16534840424835525100

namespace A021304

/-- `2*A021214(n)-A021194(n)` -/
def P16534840424835525100.Spec : Prop :=
  ∀ n, P16534840424835525100.a n = A021304 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16534840424835525100.correct : P16534840424835525100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021304, Nat.add_sub_cancel, A021304.P16534840424835525100.a, A021304.P4544040288360977447.a, A021194, A021194.P16034336651775927824.a, A021214, A021214.P6466897203467107416.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 173, -366, 216] [1, -18, 101, -192, 108] [1, -42, 706, -6096, 28993, -76662, 110772, -81000, 23328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 128, -252, 144] [1, -21, 137, -279, 162] [1, -42, 706, -6096, 28993, -76662, 110772, -81000, 23328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -24, 173, -366, 216] [1, -42, 706, -6096, 28993, -76662, 110772, -81000, 23328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021304

/-! ## A021304.P11197797036768712021

`(A026108(n)+A021164(n))/2`
-/

namespace A021304.P11197797036768712021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026108 n + A021164 n : ℚ) / 2

end

end A021304.P11197797036768712021

namespace A021304

/-- `(A026108(n)+A021164(n))/2` -/
def P11197797036768712021.Spec : Prop :=
  ∀ n, P11197797036768712021.a n = (A021304 n : ℚ)

end A021304

/-! ## A021304.P17480589796399667436

`A021134(n)+A023772(n)-A021164(n)`
-/

namespace A021304.P17480589796399667436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021134 n + (A023772 n - A021164 n)

end

end A021304.P17480589796399667436

namespace A021304

/-- `A021134(n)+A023772(n)-A021164(n)` -/
def P17480589796399667436.Spec : Prop :=
  ∀ n, P17480589796399667436.a n = A021304 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17480589796399667436.correct : P17480589796399667436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021304, Nat.add_sub_cancel, A021304.P17480589796399667436.a, A021304.P4544040288360977447.a, A021134, A021134.P8585705278944954605.a, A021164, A021164.P11643823099446317434.a, A023772, A023772.P12478676830493656327.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 173, -366, 216] [1, -17, 89, -163, 90] [1, -41, 670, -5606, 25837, -66605, 94452, -68148, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 239, -753, 540] [1, -14, 53, -76, 36] [1, -41, 670, -5606, 25837, -66605, 94452, -68148, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 113, -214, 120] [1, -21, 137, -279, 162] [1, -41, 670, -5606, 25837, -66605, 94452, -68148, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 89, -163, 90] [1, -24, 173, -366, 216] [1, -41, 670, -5606, 25837, -66605, 94452, -68148, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021304

/-!
# A021307: Decimal expansion of 1/303.

The programs for A021307, the canonical program `A021307.P12999588162684123115` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021307 has offset 0).

The definition of A021307 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021307.anchor (n : ℕ) : A021307 n = ((10 ^ (n + 1) / 303 % 10 : ℕ) : ℤ)` in `Proof.A021.A021307`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021307.P7806395335384211058

`ogf(3x^2/(1-x+x^2-x^3))`
-/

namespace A021307.P7806395335384211058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3] [1, -1, 1, -1] n

end

end A021307.P7806395335384211058

namespace A021307

/-- `ogf(3x^2/(1-x+x^2-x^3))` -/
def P7806395335384211058.Spec : Prop :=
  ∀ n, P7806395335384211058.a n = A021307 n

/-- Found by the tactic `generating_function`. -/
theorem P7806395335384211058.correct : P7806395335384211058.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021307, Nat.add_sub_cancel, A021307.P7806395335384211058.a, A021307.P12999588162684123115.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021307

/-! ## A021307.P12999588162684123115

`a(n-1)-a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021307

/-- `a(n-1)-a(n-2)+a(n-3)` -/
def P12999588162684123115.Spec : Prop :=
  ∀ n, P12999588162684123115.a n = A021307 n

theorem P12999588162684123115.correct : P12999588162684123115.Spec := by
  intro n
  simp only [A021307]

end A021307

/-!
# A021308: Decimal expansion of 1/304.

The programs for A021308, the canonical program `A021308.P10426515095626697418` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021308 has offset 0).

The definition of A021308 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021308.anchor (n : ℕ) : A021308 n = ((10 ^ (n + 1) / 304 % 10 : ℕ) : ℤ)` in `Proof.A021.A021308`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021308.P10426515095626697418

`ogf((3x^2-x^3+6x^4+x^5-5x^6+3x^7-4x^8+3x^9+2x^10-x^11-3x^12+5x^13)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021308

/-- `ogf((3x^2-x^3+6x^4+x^5-5x^6+3x^7-4x^8+3x^9+2x^10-x^11-3x^12+5x^13)/(1-x+x^9-x^10))` -/
def P10426515095626697418.Spec : Prop :=
  ∀ n, P10426515095626697418.a n = A021308 n

theorem P10426515095626697418.correct : P10426515095626697418.Spec := by
  intro n
  simp only [A021308]

end A021308

/-!
# A021312: Decimal expansion of 1/308.

The programs for A021312, the canonical program `A021312.P6038390416270078623` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021312 has offset 0).

The definition of A021312 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021312.anchor (n : ℕ) : A021312 n = ((10 ^ (n + 1) / 308 % 10 : ℕ) : ℤ)` in `Proof.A021.A021312`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021312.P3051472144185361054

`ogf((3x^2-x^3+2x^4+5x^5)/(1-x+x^3-x^4))`
-/

namespace A021312.P3051472144185361054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -1, 2, 5] [1, -1, 0, 1, -1] n

end

end A021312.P3051472144185361054

namespace A021312

/-- `ogf((3x^2-x^3+2x^4+5x^5)/(1-x+x^3-x^4))` -/
def P3051472144185361054.Spec : Prop :=
  ∀ n, P3051472144185361054.a n = A021312 n

/-- Found by the tactic `generating_function`. -/
theorem P3051472144185361054.correct : P3051472144185361054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021312, Nat.add_sub_cancel, A021312.P3051472144185361054.a, A021312.P6038390416270078623.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021312

/-! ## A021312.P6038390416270078623

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=2, a(4)=4, a(5)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021312

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P6038390416270078623.Spec : Prop :=
  ∀ n, P6038390416270078623.a n = A021312 n

theorem P6038390416270078623.correct : P6038390416270078623.Spec := by
  intro n
  simp only [A021312]

end A021312

/-!
# A021314: Expansion of 1/((1-x)*(1-2*x)*(1-10*x)*(1-11*x)).

The programs for A021314, the canonical program `A021314.P9584296389445846807` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021314 has offset 0).

The definition of A021314 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+175x^2-372x^3+220x^4))` (program `A021314.P9584296389445846807`, by `A021314.P9584296389445846807.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021314.P9584296389445846807

`ogf(1/(1-24x+175x^2-372x^3+220x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021314

/-- `ogf(1/(1-24x+175x^2-372x^3+220x^4))` -/
def P9584296389445846807.Spec : Prop :=
  ∀ n, P9584296389445846807.a n = A021314 n

theorem P9584296389445846807.correct : P9584296389445846807.Spec := by
  intro n
  simp only [A021314]

end A021314

/-! ## A021314.P17222481556316649399

`(8*11^(n+3)-10^(n+4)+5*2^(n+4)-8)/720`
-/

namespace A021314.P17222481556316649399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 11 ^ (n + 3) : ℤ) - (10 ^ (n + 4) : ℤ) + (5 * 2 ^ (n + 4) : ℤ) - 8 : ℚ) / 720

end

end A021314.P17222481556316649399

namespace A021314

/-- `(8*11^(n+3)-10^(n+4)+5*2^(n+4)-8)/720` -/
def P17222481556316649399.Spec : Prop :=
  ∀ n, P17222481556316649399.a n = (A021314 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17222481556316649399.correct : P17222481556316649399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021314, Nat.add_sub_cancel, A021314.P17222481556316649399.a, A021314.P9584296389445846807.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021314

/-! ## A021314.P17616161687197871723

`∑[A016325(n)]`
-/

namespace A021314.P17616161687197871723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021314.P17616161687197871723

namespace A021314

/-- `∑[A016325(n)]` -/
def P17616161687197871723.Spec : Prop :=
  ∀ n, P17616161687197871723.a n = A021314 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17616161687197871723.correct : P17616161687197871723.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021314, Nat.add_sub_cancel, A021314.P17616161687197871723.f1, A021314.P17616161687197871723.a, A021314.P9584296389445846807.a, A016325, A016325.P9167250881476659031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 175, -372, 220] [1] [1, -24, 175, -372, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 152, -220] [1] [1, -23, 152, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021314

/-! ## A021314.P1239629353472389143

`A016265(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021314.P1239629353472389143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016265 n + 2 * a (n - 1)

end

end A021314.P1239629353472389143

namespace A021314

/-- `A016265(n)+2*a(n-1)` -/
def P1239629353472389143.Spec : Prop :=
  ∀ n, P1239629353472389143.a n = A021314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1239629353472389143.correct : P1239629353472389143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021314] [A021314.P1239629353472389143.a, A021314.P9584296389445846807.a] [A016265, A016265.P11619284277882755989.a]

end A021314

/-! ## A021314.P13986893424300241592

`2*A021294(n)-A021284(n)`
-/

namespace A021314.P13986893424300241592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021294 n - A021284 n

end

end A021314.P13986893424300241592

namespace A021314

/-- `2*A021294(n)-A021284(n)` -/
def P13986893424300241592.Spec : Prop :=
  ∀ n, P13986893424300241592.a n = A021314 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13986893424300241592.correct : P13986893424300241592.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021314, Nat.add_sub_cancel, A021314.P13986893424300241592.a, A021314.P9584296389445846807.a, A021284, A021284.P3579301319372053362.a, A021294, A021294.P11565409429936747982.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 175, -372, 220] [1, -22, 149, -308, 180] [1, -46, 852, -8106, 42051, -118488, 178856, -134720, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -23, 162, -340, 200] [1, -46, 852, -8106, 42051, -118488, 178856, -134720, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -308, 180] [1, -24, 175, -372, 220] [1, -46, 852, -8106, 42051, -118488, 178856, -134720, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021314

/-! ## A021314.P9187282054758365875

`A016206(n+1)-A016205(n+1)`
-/

namespace A021314.P9187282054758365875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016206 (n + 1) - A016205 (n + 1)

end

end A021314.P9187282054758365875

namespace A021314

/-- `A016206(n+1)-A016205(n+1)` -/
def P9187282054758365875.Spec : Prop :=
  ∀ n, P9187282054758365875.a n = A021314 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9187282054758365875.correct : P9187282054758365875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021314, Nat.add_sub_cancel, A021314.P9187282054758365875.a, A021314.P9584296389445846807.a, A016205, A016205.P10468132449793103415.a, A016206, A016206.P1387093161979373157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 175, -372, 220] [1] [1, -24, 175, -372, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 35, -22] [1, -10] [1, -24, 175, -372, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 32, -20] [1, -11] [1, -24, 175, -372, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021314

/-! ## A021314.P11265544238419435234

`∑[A016135(n+1)-A016134(n+1)]`
-/

namespace A021314.P11265544238419435234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016135 (n + 1) - A016134 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021314.P11265544238419435234

namespace A021314

/-- `∑[A016135(n+1)-A016134(n+1)]` -/
def P11265544238419435234.Spec : Prop :=
  ∀ n, P11265544238419435234.a n = A021314 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11265544238419435234.correct : P11265544238419435234.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021314, Nat.add_sub_cancel, A021314.P11265544238419435234.f1, A021314.P11265544238419435234.a, A021314.P9584296389445846807.a, A016134, A016134.P6392671410781912586.a, A016135, A016135.P11266976335477864340.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 175, -372, 220] [1] [1, -24, 175, -372, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 22] [1, -10] [1, -23, 152, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 20] [1, -11] [1, -23, 152, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021314

/-! ## A021314.P7816294014964418355

`2*A021324(n)-A021334(n)`
-/

namespace A021314.P7816294014964418355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021324 n - A021334 n

end

end A021314.P7816294014964418355

namespace A021314

/-- `2*A021324(n)-A021334(n)` -/
def P7816294014964418355.Spec : Prop :=
  ∀ n, P7816294014964418355.a n = A021314 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7816294014964418355.correct : P7816294014964418355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021314, Nat.add_sub_cancel, A021314.P7816294014964418355.a, A021314.P9584296389445846807.a, A021324, A021324.P10372275001688117466.a, A021334, A021334.P6469325585543703025.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 175, -372, 220] [1, -25, 188, -404, 240] [1, -49, 963, -9663, 52356, -151896, 233648, -178160, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 203, -442, 264] [1, -23, 162, -340, 200] [1, -49, 963, -9663, 52356, -151896, 233648, -178160, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 188, -404, 240] [1, -24, 175, -372, 220] [1, -49, 963, -9663, 52356, -151896, 233648, -178160, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021314

/-!
# A021316: Decimal expansion of 1/312.

The programs for A021316, the canonical program `A021316.P3986677502212046447` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021316 has offset 0).

The definition of A021316 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021316.anchor (n : ℕ) : A021316 n = ((10 ^ (n + 1) / 312 % 10 : ℕ) : ℤ)` in `Proof.A021.A021316`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021316.P1275328964694165589

`ogf((3x^2-x^3+x^4+4x^5-3x^6+5x^7)/(1-x+x^2-x^3+x^4-x^5))`
-/

namespace A021316.P1275328964694165589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -1, 1, 4, -3, 5] [1, -1, 1, -1, 1, -1] n

end

end A021316.P1275328964694165589

namespace A021316

/-- `ogf((3x^2-x^3+x^4+4x^5-3x^6+5x^7)/(1-x+x^2-x^3+x^4-x^5))` -/
def P1275328964694165589.Spec : Prop :=
  ∀ n, P1275328964694165589.a n = A021316 n

/-- Found by the tactic `generating_function`. -/
theorem P1275328964694165589.correct : P1275328964694165589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021316, Nat.add_sub_cancel, A021316.P1275328964694165589.a, A021316.P3986677502212046447.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021316

/-! ## A021316.P3986677502212046447

`a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=2, a(4)=0, a(5)=5, a(6)=1, a(7)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021316

/-- `a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` -/
def P3986677502212046447.Spec : Prop :=
  ∀ n, P3986677502212046447.a n = A021316 n

theorem P3986677502212046447.correct : P3986677502212046447.Spec := by
  intro n
  simp only [A021316]

end A021316

/-!
# A021319: Decimal expansion of 1/315.

The programs for A021319, the canonical program `A021319.P9177280253071944467` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021319 has offset 0).

The definition of A021319 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021319.anchor (n : ℕ) : A021319 n = ((10 ^ (n + 1) / 315 % 10 : ℕ) : ℤ)` in `Proof.A021.A021319`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021319.P17389038176702177617

`ogf((3x^2-2x^3+6x^4)/(1-x+x^3-x^4))`
-/

namespace A021319.P17389038176702177617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -2, 6] [1, -1, 0, 1, -1] n

end

end A021319.P17389038176702177617

namespace A021319

/-- `ogf((3x^2-2x^3+6x^4)/(1-x+x^3-x^4))` -/
def P17389038176702177617.Spec : Prop :=
  ∀ n, P17389038176702177617.a n = A021319 n

/-- Found by the tactic `generating_function`. -/
theorem P17389038176702177617.correct : P17389038176702177617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021319, Nat.add_sub_cancel, A021319.P17389038176702177617.a, A021319.P9177280253071944467.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021319

/-! ## A021319.P9177280253071944467

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=1, a(4)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021319

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P9177280253071944467.Spec : Prop :=
  ∀ n, P9177280253071944467.a n = A021319 n

theorem P9177280253071944467.correct : P9177280253071944467.Spec := by
  intro n
  simp only [A021319]

end A021319

/-!
# A021320: Decimal expansion of 1/316.

The programs for A021320, the canonical program `A021320.P3883004836810491577` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021320 has offset 0).

The definition of A021320 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021320.anchor (n : ℕ) : A021320 n = ((10 ^ (n + 1) / 316 % 10 : ℕ) : ℤ)` in `Proof.A021.A021320`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021320.P3883004836810491577

`ogf((3x^2+x^3+6x^4+4x^5+5x^6+5x^7+6x^8+9x^9+6x^10+2x^11+2x^13+5x^14)/(1-x^13))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021320

/-- `ogf((3x^2+x^3+6x^4+4x^5+5x^6+5x^7+6x^8+9x^9+6x^10+2x^11+2x^13+5x^14)/(1-x^13))` -/
def P3883004836810491577.Spec : Prop :=
  ∀ n, P3883004836810491577.a n = A021320 n

theorem P3883004836810491577.correct : P3883004836810491577.Spec := by
  intro n
  simp only [A021320]

end A021320

/-!
# A021322: Decimal expansion of 1/318.

The programs for A021322, the canonical program `A021322.P5042466463961604564` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021322 has offset 0).

The definition of A021322 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021322.anchor (n : ℕ) : A021322 n = ((10 ^ (n + 1) / 318 % 10 : ℕ) : ℤ)` in `Proof.A021.A021322`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021322.P5042466463961604564

`ogf((3x^2+x^3+4x^4+4x^5+6x^6+5x^7+4x^8+8x^10+8x^11+5x^13)/(1-x^13))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021322

/-- `ogf((3x^2+x^3+4x^4+4x^5+6x^6+5x^7+4x^8+8x^10+8x^11+5x^13)/(1-x^13))` -/
def P5042466463961604564.Spec : Prop :=
  ∀ n, P5042466463961604564.a n = A021322 n

theorem P5042466463961604564.correct : P5042466463961604564.Spec := by
  intro n
  simp only [A021322]

end A021322

/-!
# A021324: Expansion of 1/((1-x)(1-2x)(1-10x)(1-12x)).

The programs for A021324, the canonical program `A021324.P10372275001688117466` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021324 has offset 0).

The definition of A021324 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+188x^2-404x^3+240x^4))` (program `A021324.P10372275001688117466`, by `A021324.P10372275001688117466.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021324.P10372275001688117466

`ogf(1/(1-25x+188x^2-404x^3+240x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021324

/-- `ogf(1/(1-25x+188x^2-404x^3+240x^4))` -/
def P10372275001688117466.Spec : Prop :=
  ∀ n, P10372275001688117466.a n = A021324 n

theorem P10372275001688117466.correct : P10372275001688117466.Spec := by
  intro n
  simp only [A021324]

end A021324

/-! ## A021324.P1795836379738212168

`∑[2^n*∑[6^(n+1)-5^(n+1)]]`
-/

namespace A021324.P1795836379738212168
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ (n + 1) : ℤ) - (5 ^ (n + 1) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021324.P1795836379738212168

namespace A021324

/-- `∑[2^n*∑[6^(n+1)-5^(n+1)]]` -/
def P1795836379738212168.Spec : Prop :=
  ∀ n, P1795836379738212168.a n = A021324 n

/-- Found by the tactic `generating_function`. -/
theorem P1795836379738212168.correct : P1795836379738212168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021324, Nat.add_sub_cancel, A021324.P1795836379738212168.f2, A021324.P1795836379738212168.f1, A021324.P1795836379738212168.a, A021324.P10372275001688117466.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021324

/-! ## A021324.P15584962570086926619

`A016205(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021324.P15584962570086926619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016205 n + 12 * a (n - 1)

end

end A021324.P15584962570086926619

namespace A021324

/-- `A016205(n)+12*a(n-1)` -/
def P15584962570086926619.Spec : Prop :=
  ∀ n, P15584962570086926619.a n = A021324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15584962570086926619.correct : P15584962570086926619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021324] [A021324.P15584962570086926619.a, A021324.P10372275001688117466.a] [A016205, A016205.P10468132449793103415.a]

end A021324

/-! ## A021324.P13622842048545568562

`∑[A016196(n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A021324.P13622842048545568562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016196 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A021324.P13622842048545568562

namespace A021324

/-- `∑[A016196(n)]+2*a(n-1)` -/
def P13622842048545568562.Spec : Prop :=
  ∀ n, P13622842048545568562.a n = A021324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13622842048545568562.correct : P13622842048545568562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021324] [A021324.P13622842048545568562.f1, A021324.P13622842048545568562.a, A021324.P10372275001688117466.a] [A016196, A016196.P17568209083229454691.a]

end A021324

/-! ## A021324.P13194052705185047625

`a(n-1)+A016267(n)+a(n-1)` with `a(0)=1`
-/

namespace A021324.P13194052705185047625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016267 n + a (n - 1))

end

end A021324.P13194052705185047625

namespace A021324

/-- `a(n-1)+A016267(n)+a(n-1)` -/
def P13194052705185047625.Spec : Prop :=
  ∀ n, P13194052705185047625.a n = A021324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13194052705185047625.correct : P13194052705185047625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021324] [A021324.P13194052705185047625.a, A021324.P10372275001688117466.a] [A016267, A016267.P17363633919416725824.a]

end A021324

/-! ## A021324.P463984869470325227

`2*A021279(n)-A021268(n)`
-/

namespace A021324.P463984869470325227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021279 n - A021268 n

end

end A021324.P463984869470325227

namespace A021324

/-- `2*A021279(n)-A021268(n)` -/
def P463984869470325227.Spec : Prop :=
  ∀ n, P463984869470325227.a n = A021324 n

/-- Found by the tactic `common_recurrence`. -/
theorem P463984869470325227.correct : P463984869470325227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021324, Nat.add_sub_cancel, A021324.P463984869470325227.a, A021324.P10372275001688117466.a, A021268, A021268.P2729354166550572141.a, A021279, A021279.P147926018533270593.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 188, -404, 240] [1, -21, 136, -276, 160] [1, -46, 849, -8028, 41352, -115872, 174224, -130880, 38400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 158, -328, 192] [1, -23, 162, -340, 200] [1, -46, 849, -8028, 41352, -115872, 174224, -130880, 38400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -25, 188, -404, 240] [1, -46, 849, -8028, 41352, -115872, 174224, -130880, 38400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021324

/-! ## A021324.P3533375311757515350

`(A021334(n)+A021314(n))/2`
-/

namespace A021324.P3533375311757515350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021334 n + A021314 n : ℚ) / 2

end

end A021324.P3533375311757515350

namespace A021324

/-- `(A021334(n)+A021314(n))/2` -/
def P3533375311757515350.Spec : Prop :=
  ∀ n, P3533375311757515350.a n = (A021324 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3533375311757515350.correct : P3533375311757515350.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021324, Nat.add_sub_cancel, A021324.P3533375311757515350.a, A021324.P10372275001688117466.a, A021314, A021314.P9584296389445846807.a, A021334, A021334.P6469325585543703025.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 188, -404, 240] [1, -24, 175, -372, 220] [1, -49, 963, -9663, 52356, -151896, 233648, -178160, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 203, -442, 264] [1, -23, 162, -340, 200] [1, -49, 963, -9663, 52356, -151896, 233648, -178160, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 175, -372, 220] [1, -25, 188, -404, 240] [1, -49, 963, -9663, 52356, -151896, 233648, -178160, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021324

/-!
# A021328: Decimal expansion of 1/324.

The programs for A021328, the canonical program `A021328.P2085143514869717758` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021328 has offset 0).

The definition of A021328 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021328.anchor (n : ℕ) : A021328 n = ((10 ^ (n + 1) / 324 % 10 : ℕ) : ℤ)` in `Proof.A021.A021328`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021328.P2085143514869717758

`ogf((3x^2+8x^4+6x^5+4x^6+x^7+9x^8+7x^9+5x^10)/(1-x^9))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021328

/-- `ogf((3x^2+8x^4+6x^5+4x^6+x^7+9x^8+7x^9+5x^10)/(1-x^9))` -/
def P2085143514869717758.Spec : Prop :=
  ∀ n, P2085143514869717758.a n = A021328 n

theorem P2085143514869717758.correct : P2085143514869717758.Spec := by
  intro n
  simp only [A021328]

end A021328

/-!
# A021329: Decimal expansion of 1/325.

The programs for A021329, the canonical program `A021329.P6679805031005277885` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021329 has offset 0).

The definition of A021329 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021329.anchor (n : ℕ) : A021329 n = ((10 ^ (n + 1) / 325 % 10 : ℕ) : ℤ)` in `Proof.A021.A021329`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021329.P10705586971418383986

`ogf((3x^2-3x^3+7x^4+2x^5)/(1-x+x^3-x^4))`
-/

namespace A021329.P10705586971418383986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -3, 7, 2] [1, -1, 0, 1, -1] n

end

end A021329.P10705586971418383986

namespace A021329

/-- `ogf((3x^2-3x^3+7x^4+2x^5)/(1-x+x^3-x^4))` -/
def P10705586971418383986.Spec : Prop :=
  ∀ n, P10705586971418383986.a n = A021329 n

/-- Found by the tactic `generating_function`. -/
theorem P10705586971418383986.correct : P10705586971418383986.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021329, Nat.add_sub_cancel, A021329.P10705586971418383986.a, A021329.P6679805031005277885.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021329

/-! ## A021329.P6679805031005277885

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=0, a(4)=7, a(5)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021329

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P6679805031005277885.Spec : Prop :=
  ∀ n, P6679805031005277885.a n = A021329 n

theorem P6679805031005277885.correct : P6679805031005277885.Spec := by
  intro n
  simp only [A021329]

end A021329

/-!
# A021332: Decimal expansion of 1/328.

The programs for A021332, the canonical program `A021332.P9912789196886203461` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021332 has offset 0).

The definition of A021332 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021332.anchor (n : ℕ) : A021332 n = ((10 ^ (n + 1) / 328 % 10 : ℕ) : ℤ)` in `Proof.A021.A021332`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021332.P9912789196886203461

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=0, a(4)=4, a(5)=8, a(6)=7, a(7)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021332

/-- `a(n-5)` -/
def P9912789196886203461.Spec : Prop :=
  ∀ n, (P9912789196886203461.a n : ℤ) = A021332 n

theorem P9912789196886203461.correct : P9912789196886203461.Spec := by
  intro n
  simp only [A021332]

end A021332

/-!
# A021334: Expansion of 1/((1-x)(1-2x)(1-11x)(1-12x)).

The programs for A021334, the canonical program `A021334.P6469325585543703025` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021334 has offset 0).

The definition of A021334 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+203x^2-442x^3+264x^4))` (program `A021334.P6469325585543703025`, by `A021334.P6469325585543703025.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021334.P6469325585543703025

`ogf(1/(1-26x+203x^2-442x^3+264x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021334

/-- `ogf(1/(1-26x+203x^2-442x^3+264x^4))` -/
def P6469325585543703025.Spec : Prop :=
  ∀ n, P6469325585543703025.a n = A021334 n

theorem P6469325585543703025.correct : P6469325585543703025.Spec := by
  intro n
  simp only [A021334]

end A021334

/-! ## A021334.P11930434218737657758

`(9*12^(n+3)-11^(n+4)+11*2^(n+3)-9)/990`
-/

namespace A021334.P11930434218737657758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * 12 ^ (n + 3) : ℤ) - (11 ^ (n + 4) : ℤ) + (11 * 2 ^ (n + 3) : ℤ) - 9 : ℚ) / 990

end

end A021334.P11930434218737657758

namespace A021334

/-- `(9*12^(n+3)-11^(n+4)+11*2^(n+3)-9)/990` -/
def P11930434218737657758.Spec : Prop :=
  ∀ n, P11930434218737657758.a n = (A021334 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11930434218737657758.correct : P11930434218737657758.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021334, Nat.add_sub_cancel, A021334.P11930434218737657758.a, A021334.P6469325585543703025.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021334

/-! ## A021334.P14665565548833177771

`∑[A016633(n)]`
-/

namespace A021334.P14665565548833177771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021334.P14665565548833177771

namespace A021334

/-- `∑[A016633(n)]` -/
def P14665565548833177771.Spec : Prop :=
  ∀ n, P14665565548833177771.a n = A021334 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14665565548833177771.correct : P14665565548833177771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021334, Nat.add_sub_cancel, A021334.P14665565548833177771.f1, A021334.P14665565548833177771.a, A021334.P6469325585543703025.a, A016633, A016633.P13745256763483574386.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 203, -442, 264] [1] [1, -26, 203, -442, 264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 178, -264] [1] [1, -25, 178, -264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021334

/-! ## A021334.P9325626994755065228

`A016268(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021334.P9325626994755065228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016268 n + 2 * a (n - 1)

end

end A021334.P9325626994755065228

namespace A021334

/-- `A016268(n)+2*a(n-1)` -/
def P9325626994755065228.Spec : Prop :=
  ∀ n, P9325626994755065228.a n = A021334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9325626994755065228.correct : P9325626994755065228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021334] [A021334.P9325626994755065228.a, A021334.P6469325585543703025.a] [A016268, A016268.P13622500498115509029.a]

end A021334

/-! ## A021334.P8931857597099998787

`A016206(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021334.P8931857597099998787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016206 n + 12 * a (n - 1)

end

end A021334.P8931857597099998787

namespace A021334

/-- `A016206(n)+12*a(n-1)` -/
def P8931857597099998787.Spec : Prop :=
  ∀ n, P8931857597099998787.a n = A021334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8931857597099998787.correct : P8931857597099998787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021334] [A021334.P8931857597099998787.a, A021334.P6469325585543703025.a] [A016206, A016206.P1387093161979373157.a]

end A021334

/-! ## A021334.P3289133586407938657

`A016207(n)+22*a(n-1)/2` with `a(0)=1`
-/

namespace A021334.P3289133586407938657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A016207 n : ℚ) + 22 * a (n - 1) / 2

end

end A021334.P3289133586407938657

namespace A021334

/-- `A016207(n)+22*a(n-1)/2` -/
def P3289133586407938657.Spec : Prop :=
  ∀ n, P3289133586407938657.a n = (A021334 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3289133586407938657.correct : P3289133586407938657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021334] [A021334.P3289133586407938657.a, A021334.P6469325585543703025.a] [A016207, A016207.P7933709714898111587.a]

end A021334

/-! ## A021334.P2306694353755168760

`2*A021324(n)-A021314(n)`
-/

namespace A021334.P2306694353755168760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021324 n - A021314 n

end

end A021334.P2306694353755168760

namespace A021334

/-- `2*A021324(n)-A021314(n)` -/
def P2306694353755168760.Spec : Prop :=
  ∀ n, P2306694353755168760.a n = A021334 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2306694353755168760.correct : P2306694353755168760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021334, Nat.add_sub_cancel, A021334.P2306694353755168760.a, A021334.P6469325585543703025.a, A021314, A021314.P9584296389445846807.a, A021324, A021324.P10372275001688117466.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 203, -442, 264] [1, -24, 175, -372, 220] [1, -50, 1002, -10236, 56289, -164922, 255284, -195448, 58080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 188, -404, 240] [1, -25, 189, -407, 242] [1, -50, 1002, -10236, 56289, -164922, 255284, -195448, 58080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 175, -372, 220] [1, -26, 203, -442, 264] [1, -50, 1002, -10236, 56289, -164922, 255284, -195448, 58080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021334

/-! ## A021334.P7753767922827805983

`A016207(n+1)-A016206(n+1)`
-/

namespace A021334.P7753767922827805983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016207 (n + 1) - A016206 (n + 1)

end

end A021334.P7753767922827805983

namespace A021334

/-- `A016207(n+1)-A016206(n+1)` -/
def P7753767922827805983.Spec : Prop :=
  ∀ n, P7753767922827805983.a n = A021334 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7753767922827805983.correct : P7753767922827805983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021334, Nat.add_sub_cancel, A021334.P7753767922827805983.a, A021334.P6469325585543703025.a, A016206, A016206.P1387093161979373157.a, A016207, A016207.P7933709714898111587.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 203, -442, 264] [1] [1, -26, 203, -442, 264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 38, -24] [1, -11] [1, -26, 203, -442, 264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 35, -22] [1, -12] [1, -26, 203, -442, 264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021334

/-! ## A021334.P10487036620039363959

`a(n-1)+A016633(n)+A000007(n)` with `a(0)=1`
-/

namespace A021334.P10487036620039363959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016633 n + A000007 n)

end

end A021334.P10487036620039363959

namespace A021334

/-- `a(n-1)+A016633(n)+A000007(n)` -/
def P10487036620039363959.Spec : Prop :=
  ∀ n, P10487036620039363959.a n = A021334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10487036620039363959.correct : P10487036620039363959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021334] [A021334.P10487036620039363959.a, A021334.P6469325585543703025.a] [A000007, A000007.P6599383543502402472.a, A016633, A016633.P13745256763483574386.a]

end A021334

/-! ## A021334.P18220351965510630173

`a(n-1)+A016633(n)*A057427(n)` with `a(0)=1`
-/

namespace A021334.P18220351965510630173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A016633 n * A057427 n

end

end A021334.P18220351965510630173

namespace A021334

/-- `a(n-1)+A016633(n)*A057427(n)` -/
def P18220351965510630173.Spec : Prop :=
  ∀ n, P18220351965510630173.a n = A021334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18220351965510630173.correct : P18220351965510630173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021334] [A021334.P18220351965510630173.a, A021334.P6469325585543703025.a] [A016633, A016633.P13745256763483574386.a, A057427, A057427.P17645173493419391152.a]

end A021334

/-!
# A021337: Decimal expansion of 1/333.

The programs for A021337, the canonical program `A021337.P9515870575987216114` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021337 has offset 0).

The definition of A021337 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021337.anchor (n : ℕ) : A021337 n = ((10 ^ (n + 1) / 333 % 10 : ℕ) : ℤ)` in `Proof.A021.A021337`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021337.P9515870575987216114

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021337

/-- `a(n-3)` -/
def P9515870575987216114.Spec : Prop :=
  ∀ n, (P9515870575987216114.a n : ℤ) = A021337 n

theorem P9515870575987216114.correct : P9515870575987216114.Spec := by
  intro n
  simp only [A021337]

end A021337

/-!
# A021344: Expansion of 1/((1-x)*(1-3*x)*(1-4*x)*(1-5*x)).

The programs for A021344, the canonical program `A021344.P500651923286587914` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021344 has offset 0).

The definition of A021344 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+59x^2-107x^3+60x^4))` (program `A021344.P500651923286587914`, by `A021344.P500651923286587914.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021344.P500651923286587914

`ogf(1/(1-13x+59x^2-107x^3+60x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021344

/-- `ogf(1/(1-13x+59x^2-107x^3+60x^4))` -/
def P500651923286587914.Spec : Prop :=
  ∀ n, P500651923286587914.a n = A021344 n

theorem P500651923286587914.correct : P500651923286587914.Spec := by
  intro n
  simp only [A021344]

end A021344

/-! ## A021344.P2741892672048182968

`13*a(n-1)-59*a(n-2)+107*a(n-3)-60*a(n-4)` with `a(0)=1, a(1)=13, a(2)=110, a(3)=770`
-/

namespace A021344.P2741892672048182968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 110, 770] fun n a =>
  13 * a (n - 1) - 59 * a (n - 2) + 107 * a (n - 3) - 60 * a (n - 4)

end

end A021344.P2741892672048182968

namespace A021344

/-- `13*a(n-1)-59*a(n-2)+107*a(n-3)-60*a(n-4)` -/
def P2741892672048182968.Spec : Prop :=
  ∀ n, P2741892672048182968.a n = A021344 n

/-- Found by the tactic `generating_function`. -/
theorem P2741892672048182968.correct : P2741892672048182968.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P2741892672048182968.a, A021344.P500651923286587914.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021344

/-! ## A021344.P16034157826076336967

`1/24*(375*5^n-512*4^n+162*3^n-1)`
-/

namespace A021344.P16034157826076336967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 24 * ((375 * 5 ^ n : ℤ) - (512 * 4 ^ n : ℤ) + (162 * 3 ^ n : ℤ) - 1 : ℚ)

end

end A021344.P16034157826076336967

namespace A021344

/-- `1/24*(375*5^n-512*4^n+162*3^n-1)` -/
def P16034157826076336967.Spec : Prop :=
  ∀ n, P16034157826076336967.a n = (A021344 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16034157826076336967.correct : P16034157826076336967.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P16034157826076336967.a, A021344.P500651923286587914.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021344

/-! ## A021344.P11167098392256274486

`∑[A016753(n)]`
-/

namespace A021344.P11167098392256274486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021344.P11167098392256274486

namespace A021344

/-- `∑[A016753(n)]` -/
def P11167098392256274486.Spec : Prop :=
  ∀ n, P11167098392256274486.a n = A021344 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11167098392256274486.correct : P11167098392256274486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P11167098392256274486.f1, A021344.P11167098392256274486.a, A021344.P500651923286587914.a, A016753, A016753.P4778269406227184547.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 47, -60] [1] [1, -12, 47, -60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P14106520879310203608

`∑[A245019(n+2)/2]`
-/

namespace A021344.P14106520879310203608
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245019 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021344.P14106520879310203608

namespace A021344

/-- `∑[A245019(n+2)/2]` -/
def P14106520879310203608.Spec : Prop :=
  ∀ n, P14106520879310203608.a n = (A021344 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14106520879310203608.correct : P14106520879310203608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P14106520879310203608.f1, A021344.P14106520879310203608.a, A021344.P500651923286587914.a, A245019, A245019.P16773901950714333175.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P18232195686785384779

`A016218(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021344.P18232195686785384779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016218 n + 3 * a (n - 1)

end

end A021344.P18232195686785384779

namespace A021344

/-- `A016218(n)+3*a(n-1)` -/
def P18232195686785384779.Spec : Prop :=
  ∀ n, P18232195686785384779.a n = A021344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18232195686785384779.correct : P18232195686785384779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021344] [A021344.P18232195686785384779.a, A021344.P500651923286587914.a] [A016218, A016218.P1662710567458199228.a]

end A021344

/-! ## A021344.P12587319311925488120

`A016209(n+1)-A016208(n+1)`
-/

namespace A021344.P12587319311925488120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016209 (n + 1) - A016208 (n + 1)

end

end A021344.P12587319311925488120

namespace A021344

/-- `A016209(n+1)-A016208(n+1)` -/
def P12587319311925488120.Spec : Prop :=
  ∀ n, P12587319311925488120.a n = A021344 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12587319311925488120.correct : P12587319311925488120.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P12587319311925488120.a, A021344.P500651923286587914.a, A016208, A016208.P12265354449877673901.a, A016209, A016209.P3978607685772921139.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 23, -15] [1, -4] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -8, 19, -12] [1, -5] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P5232573319042797084

`∑[A005060(n+2)-A005059(n+2)]`
-/

namespace A021344.P5232573319042797084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 (n + 2) - A005059 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021344.P5232573319042797084

namespace A021344

/-- `∑[A005060(n+2)-A005059(n+2)]` -/
def P5232573319042797084.Spec : Prop :=
  ∀ n, P5232573319042797084.a n = A021344 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5232573319042797084.correct : P5232573319042797084.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P5232573319042797084.f1, A021344.P5232573319042797084.a, A021344.P500651923286587914.a, A005059, A005059.P6285211703840618083.a, A005060, A005060.P7488201636543484447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P16164774622826435618

`∑[A005059(n+2)-A005061(n+2)]`
-/

namespace A021344.P16164774622826435618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 2) - A005061 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021344.P16164774622826435618

namespace A021344

/-- `∑[A005059(n+2)-A005061(n+2)]` -/
def P16164774622826435618.Spec : Prop :=
  ∀ n, P16164774622826435618.a n = A021344 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16164774622826435618.correct : P16164774622826435618.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P16164774622826435618.f1, A021344.P16164774622826435618.a, A021344.P500651923286587914.a, A005059, A005059.P6285211703840618083.a, A005061, A005061.P16496871994776631977.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P1142490050292788286

`A025211(n)-A056511(A020742(n))`
-/

namespace A021344.P1142490050292788286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025211 n - A056511 (A020742 n).toNat

end

end A021344.P1142490050292788286

namespace A021344

/-- `A025211(n)-A056511(A020742(n))` -/
def P1142490050292788286.Spec : Prop :=
  ∀ n, P1142490050292788286.a n = A021344 n

end A021344

/-! ## A021344.P4276902564214901768

`A025211(n)+A025211(n)-A000481(n+5)`
-/

namespace A021344.P4276902564214901768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025211 n + (A025211 n - A000481 (n + 5))

end

end A021344.P4276902564214901768

namespace A021344

/-- `A025211(n)+A025211(n)-A000481(n+5)` -/
def P4276902564214901768.Spec : Prop :=
  ∀ n, P4276902564214901768.a n = A021344 n

end A021344

/-! ## A021344.P12969836338682685067

`A056511(2*n+9)-(A056511(2*n+7)+A056511(2*n+7))`
-/

namespace A021344.P12969836338682685067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056511 (2 * n + 9) - (A056511 (2 * n + 7) + A056511 (2 * n + 7))

end

end A021344.P12969836338682685067

namespace A021344

/-- `A056511(2*n+9)-(A056511(2*n+7)+A056511(2*n+7))` -/
def P12969836338682685067.Spec : Prop :=
  ∀ n, P12969836338682685067.a n = A021344 n

end A021344

/-! ## A021344.P2304867883891912062

`A016218(n+1)-A016209(n+1)`
-/

namespace A021344.P2304867883891912062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016218 (n + 1) - A016209 (n + 1)

end

end A021344.P2304867883891912062

namespace A021344

/-- `A016218(n+1)-A016209(n+1)` -/
def P2304867883891912062.Spec : Prop :=
  ∀ n, P2304867883891912062.a n = A021344 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2304867883891912062.correct : P2304867883891912062.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P2304867883891912062.a, A021344.P500651923286587914.a, A016209, A016209.P3978607685772921139.a, A016218, A016218.P1662710567458199228.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 29, -20] [1, -3] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 23, -15] [1, -4] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P5731719918896862859

`2*A025211(n)-A000481(n+5)`
-/

namespace A021344.P5731719918896862859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025211 n - A000481 (n + 5)

end

end A021344.P5731719918896862859

namespace A021344

/-- `2*A025211(n)-A000481(n+5)` -/
def P5731719918896862859.Spec : Prop :=
  ∀ n, P5731719918896862859.a n = A021344 n

end A021344

/-! ## A021344.P11233435399197948872

`(A016218(n+1)-A016208(n+1))/2`
-/

namespace A021344.P11233435399197948872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016218 (n + 1) - A016208 (n + 1) : ℚ) / 2

end

end A021344.P11233435399197948872

namespace A021344

/-- `(A016218(n+1)-A016208(n+1))/2` -/
def P11233435399197948872.Spec : Prop :=
  ∀ n, P11233435399197948872.a n = (A021344 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11233435399197948872.correct : P11233435399197948872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P11233435399197948872.a, A021344.P500651923286587914.a, A016208, A016208.P12265354449877673901.a, A016218, A016218.P1662710567458199228.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 59, -107, 60] [1] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 29, -20] [1, -3] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -8, 19, -12] [1, -5] [1, -13, 59, -107, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-! ## A021344.P4242696841655457620

`2*A021354(n)-A021414(n)`
-/

namespace A021344.P4242696841655457620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021354 n - A021414 n

end

end A021344.P4242696841655457620

namespace A021344

/-- `2*A021354(n)-A021414(n)` -/
def P4242696841655457620.Spec : Prop :=
  ∀ n, P4242696841655457620.a n = A021344 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4242696841655457620.correct : P4242696841655457620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021344, Nat.add_sub_cancel, A021344.P4242696841655457620.a, A021344.P500651923286587914.a, A021354, A021354.P14866241064526450960.a, A021414, A021414.P12530873902836268994.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 59, -107, 60] [1, -14, 67, -126, 72] [1, -27, 308, -1930, 7221, -16379, 21750, -15264, 4320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -12, 51, -88, 48] [1, -27, 308, -1930, 7221, -16379, 21750, -15264, 4320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -13, 59, -107, 60] [1, -27, 308, -1930, 7221, -16379, 21750, -15264, 4320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021344

/-!
# A021354: Expansion of 1/((1-x)(1-3x)(1-4x)(1-6x)).

The programs for A021354, the canonical program `A021354.P14866241064526450960` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021354 has offset 0).

The definition of A021354 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+67x^2-126x^3+72x^4))` (program `A021354.P14866241064526450960`, by `A021354.P14866241064526450960.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021354.P14866241064526450960

`ogf(1/(1-14x+67x^2-126x^3+72x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021354

/-- `ogf(1/(1-14x+67x^2-126x^3+72x^4))` -/
def P14866241064526450960.Spec : Prop :=
  ∀ n, P14866241064526450960.a n = A021354 n

theorem P14866241064526450960.correct : P14866241064526450960.Spec := by
  intro n
  simp only [A021354]

end A021354

/-! ## A021354.P14877849323683355384

`14*a(n-1)-67*a(n-2)+126*a(n-3)-72*a(n-4)` with `a(0)=1, a(1)=14, a(2)=129, a(3)=994`
-/

namespace A021354.P14877849323683355384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14, 129, 994] fun n a =>
  14 * a (n - 1) - 67 * a (n - 2) + 126 * a (n - 3) - 72 * a (n - 4)

end

end A021354.P14877849323683355384

namespace A021354

/-- `14*a(n-1)-67*a(n-2)+126*a(n-3)-72*a(n-4)` -/
def P14877849323683355384.Spec : Prop :=
  ∀ n, P14877849323683355384.a n = A021354 n

/-- Found by the tactic `generating_function`. -/
theorem P14877849323683355384.correct : P14877849323683355384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021354, Nat.add_sub_cancel, A021354.P14877849323683355384.a, A021354.P14866241064526450960.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021354

/-! ## A021354.P11775580334163747805

`(216*6^n-320*4^n+135*3^n-1)/30`
-/

namespace A021354.P11775580334163747805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((216 * 6 ^ n : ℤ) - (320 * 4 ^ n : ℤ) + (135 * 3 ^ n : ℤ) - 1 : ℚ) / 30

end

end A021354.P11775580334163747805

namespace A021354

/-- `(216*6^n-320*4^n+135*3^n-1)/30` -/
def P11775580334163747805.Spec : Prop :=
  ∀ n, P11775580334163747805.a n = (A021354 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11775580334163747805.correct : P11775580334163747805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021354, Nat.add_sub_cancel, A021354.P11775580334163747805.a, A021354.P14866241064526450960.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021354

/-! ## A021354.P13652358289416477748

`∑[A016765(n)]`
-/

namespace A021354.P13652358289416477748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016765 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021354.P13652358289416477748

namespace A021354

/-- `∑[A016765(n)]` -/
def P13652358289416477748.Spec : Prop :=
  ∀ n, P13652358289416477748.a n = A021354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13652358289416477748.correct : P13652358289416477748.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021354, Nat.add_sub_cancel, A021354.P13652358289416477748.f1, A021354.P13652358289416477748.a, A021354.P14866241064526450960.a, A016765, A016765.P12707879281516995447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 67, -126, 72] [1] [1, -14, 67, -126, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 54, -72] [1] [1, -13, 54, -72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021354

/-! ## A021354.P10221565246432860932

`A016222(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021354.P10221565246432860932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016222 n + 3 * a (n - 1)

end

end A021354.P10221565246432860932

namespace A021354

/-- `A016222(n)+3*a(n-1)` -/
def P10221565246432860932.Spec : Prop :=
  ∀ n, P10221565246432860932.a n = A021354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10221565246432860932.correct : P10221565246432860932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021354] [A021354.P10221565246432860932.a, A021354.P14866241064526450960.a] [A016222, A016222.P9048036607457873513.a]

end A021354

/-! ## A021354.P17935500783310830589

`2*A021076(n)-A021029(n)`
-/

namespace A021354.P17935500783310830589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021076 n - A021029 n

end

end A021354.P17935500783310830589

namespace A021354

/-- `2*A021076(n)-A021029(n)` -/
def P17935500783310830589.Spec : Prop :=
  ∀ n, P17935500783310830589.a n = A021354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17935500783310830589.correct : P17935500783310830589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021354, Nat.add_sub_cancel, A021354.P17935500783310830589.a, A021354.P14866241064526450960.a, A021029, A021029.P17291718932762861534.a, A021076, A021076.P3940765071836404375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -12, 47, -72, 36] [1, -26, 282, -1660, 5777, -12114, 14868, -9720, 2592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -13, 57, -99, 54] [1, -26, 282, -1660, 5777, -12114, 14868, -9720, 2592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 47, -72, 36] [1, -14, 67, -126, 72] [1, -26, 282, -1660, 5777, -12114, 14868, -9720, 2592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021354

/-! ## A021354.P8705706096026017422

`A016222(n+1)-A016211(n+1)`
-/

namespace A021354.P8705706096026017422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016222 (n + 1) - A016211 (n + 1)

end

end A021354.P8705706096026017422

namespace A021354

/-- `A016222(n+1)-A016211(n+1)` -/
def P8705706096026017422.Spec : Prop :=
  ∀ n, P8705706096026017422.a n = A021354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8705706096026017422.correct : P8705706096026017422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021354, Nat.add_sub_cancel, A021354.P8705706096026017422.a, A021354.P14866241064526450960.a, A016211, A016211.P5068018464670714855.a, A016222, A016222.P9048036607457873513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 67, -126, 72] [1] [1, -14, 67, -126, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 34, -24] [1, -3] [1, -14, 67, -126, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 27, -18] [1, -4] [1, -14, 67, -126, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021354

/-! ## A021354.P4518045585541917245

`2*A021374(n)-A021503(n)`
-/

namespace A021354.P4518045585541917245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021374 n - A021503 n

end

end A021354.P4518045585541917245

namespace A021354

/-- `2*A021374(n)-A021503(n)` -/
def P4518045585541917245.Spec : Prop :=
  ∀ n, P4518045585541917245.a n = A021354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4518045585541917245.correct : P4518045585541917245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021354, Nat.add_sub_cancel, A021354.P4518045585541917245.a, A021354.P14866241064526450960.a, A021374, A021374.P3500286924474961342.a, A021503, A021503.P17777882166042042487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -16, 83, -164, 96] [1, -30, 374, -2524, 10041, -23942, 33072, -23904, 6912] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -12, 51, -88, 48] [1, -30, 374, -2524, 10041, -23942, 33072, -23904, 6912] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -14, 67, -126, 72] [1, -30, 374, -2524, 10041, -23942, 33072, -23904, 6912] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021354

/-! ## A021354.P1723792982650169327

`∑[A020594(n)/A000079(n)]`
-/

namespace A021354.P1723792982650169327
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020594 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021354.P1723792982650169327

namespace A021354

/-- `∑[A020594(n)/A000079(n)]` -/
def P1723792982650169327.Spec : Prop :=
  ∀ n, P1723792982650169327.a n = (A021354 n : ℚ)

end A021354

/-!
# A021355: Decimal expansion of 1/351.

The programs for A021355, the canonical program `A021355.P8065996215196989065` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021355 has offset 0).

The definition of A021355 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021355.anchor (n : ℕ) : A021355 n = ((10 ^ (n + 1) / 351 % 10 : ℕ) : ℤ)` in `Proof.A021.A021355`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021355.P8065996215196989065

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=8, a(4)=4, a(5)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021355

/-- `a(n-6)` -/
def P8065996215196989065.Spec : Prop :=
  ∀ n, (P8065996215196989065.a n : ℤ) = A021355 n

theorem P8065996215196989065.correct : P8065996215196989065.Spec := by
  intro n
  simp only [A021355]

end A021355

/-!
# A021356: Decimal expansion of 1/352.

The programs for A021356, the canonical program `A021356.P13931686046001057747` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021356 has offset 0).

The definition of A021356 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021356.anchor (n : ℕ) : A021356 n = ((10 ^ (n + 1) / 352 % 10 : ℕ) : ℤ)` in `Proof.A021.A021356`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021356.P9232391183332680124

`ogf((2x^2+8x^3+2x^4-8x^5+5x^6)/(1-x^2))`
-/

namespace A021356.P9232391183332680124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 8, 2, -8, 5] [1, 0, -1] n

end

end A021356.P9232391183332680124

namespace A021356

/-- `ogf((2x^2+8x^3+2x^4-8x^5+5x^6)/(1-x^2))` -/
def P9232391183332680124.Spec : Prop :=
  ∀ n, P9232391183332680124.a n = A021356 n

/-- Found by the tactic `generating_function`. -/
theorem P9232391183332680124.correct : P9232391183332680124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021356, Nat.add_sub_cancel, A021356.P9232391183332680124.a, A021356.P13931686046001057747.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021356

/-! ## A021356.P13931686046001057747

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=8, a(4)=4, a(5)=0, a(6)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021356

/-- `a(n-2)` -/
def P13931686046001057747.Spec : Prop :=
  ∀ n, (P13931686046001057747.a n : ℤ) = A021356 n

theorem P13931686046001057747.correct : P13931686046001057747.Spec := by
  intro n
  simp only [A021356]

end A021356

/-!
# A021364: Expansion of 1/((1-x)*(1-3*x)*(1-4*x)*(1-7*x)).

The programs for A021364, the canonical program `A021364.P13091299508581558463` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021364 has offset 0).

The definition of A021364 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+75x^2-145x^3+84x^4))` (program `A021364.P13091299508581558463`, by `A021364.P13091299508581558463.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021364.P13091299508581558463

`ogf(1/(1-15x+75x^2-145x^3+84x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021364

/-- `ogf(1/(1-15x+75x^2-145x^3+84x^4))` -/
def P13091299508581558463.Spec : Prop :=
  ∀ n, P13091299508581558463.a n = A021364 n

theorem P13091299508581558463.correct : P13091299508581558463.Spec := by
  intro n
  simp only [A021364]

end A021364

/-! ## A021364.P6123824158283261816

`(7^(n+3)-2*4^(n+4)+3^(n+5)-2)/72`
-/

namespace A021364.P6123824158283261816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 3) : ℤ) - (2 * 4 ^ (n + 4) : ℤ) + (3 ^ (n + 5) : ℤ) - 2 : ℚ) / 72

end

end A021364.P6123824158283261816

namespace A021364

/-- `(7^(n+3)-2*4^(n+4)+3^(n+5)-2)/72` -/
def P6123824158283261816.Spec : Prop :=
  ∀ n, P6123824158283261816.a n = (A021364 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6123824158283261816.correct : P6123824158283261816.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P6123824158283261816.a, A021364.P13091299508581558463.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021364

/-! ## A021364.P9965861580039778130

`∑[A016801(n)]`
-/

namespace A021364.P9965861580039778130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016801 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021364.P9965861580039778130

namespace A021364

/-- `∑[A016801(n)]` -/
def P9965861580039778130.Spec : Prop :=
  ∀ n, P9965861580039778130.a n = A021364 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9965861580039778130.correct : P9965861580039778130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P9965861580039778130.f1, A021364.P9965861580039778130.a, A021364.P13091299508581558463.a, A016801, A016801.P14614971766338851379.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 75, -145, 84] [1] [1, -15, 75, -145, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 61, -84] [1] [1, -14, 61, -84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021364

/-! ## A021364.P8286800886036945506

`A016223(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021364.P8286800886036945506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 3 * a (n - 1)

end

end A021364.P8286800886036945506

namespace A021364

/-- `A016223(n)+3*a(n-1)` -/
def P8286800886036945506.Spec : Prop :=
  ∀ n, P8286800886036945506.a n = A021364 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8286800886036945506.correct : P8286800886036945506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021364] [A021364.P8286800886036945506.a, A021364.P13091299508581558463.a] [A016223, A016223.P164311373200678122.a]

end A021364

/-! ## A021364.P6592413049815079896

`∑[A016138(n)+4*a(n-1)]` with `a(0)=1`
-/

namespace A021364.P6592413049815079896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016138 n + 4 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021364.P6592413049815079896

namespace A021364

/-- `∑[A016138(n)+4*a(n-1)]` -/
def P6592413049815079896.Spec : Prop :=
  ∀ n, P6592413049815079896.a n = A021364 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6592413049815079896.correct : P6592413049815079896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021364] [A021364.P6592413049815079896.f1, A021364.P6592413049815079896.a, A021364.P13091299508581558463.a] [A016138, A016138.P16394303589190341108.a]

end A021364

/-! ## A021364.P4312952925267439053

`A016801(floor(acot(n)+n))+a(n-1)` with `a(0)=1`
-/

namespace A021364.P4312952925267439053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016801 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat + a (n - 1)

end

end A021364.P4312952925267439053

namespace A021364

/-- `A016801(floor(acot(n)+n))+a(n-1)` -/
def P4312952925267439053.Spec : Prop :=
  ∀ n, P4312952925267439053.a n = A021364 n

end A021364

/-! ## A021364.P17807974236192308405

`2*A021079(n)-A021034(n)`
-/

namespace A021364.P17807974236192308405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021079 n - A021034 n

end

end A021364.P17807974236192308405

namespace A021364

/-- `2*A021079(n)-A021034(n)` -/
def P17807974236192308405.Spec : Prop :=
  ∀ n, P17807974236192308405.a n = A021364 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17807974236192308405.correct : P17807974236192308405.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P17807974236192308405.a, A021364.P13091299508581558463.a, A021034, A021034.P13080570341910062862.a, A021079, A021079.P17985615466560573406.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -13, 53, -83, 42] [1, -28, 323, -1998, 7231, -15632, 19637, -13062, 3528] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -14, 64, -114, 63] [1, -28, 323, -1998, 7231, -15632, 19637, -13062, 3528] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -15, 75, -145, 84] [1, -28, 323, -1998, 7231, -15632, 19637, -13062, 3528] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021364

/-! ## A021364.P14477522496731648880

`A021424(n)+A021424(n)-A021754(n)`
-/

namespace A021364.P14477522496731648880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021424 n + (A021424 n - A021754 n)

end

end A021364.P14477522496731648880

namespace A021364

/-- `A021424(n)+A021424(n)-A021754(n)` -/
def P14477522496731648880.Spec : Prop :=
  ∀ n, P14477522496731648880.a n = A021364 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14477522496731648880.correct : P14477522496731648880.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P14477522496731648880.a, A021364.P13091299508581558463.a, A021424, A021424.P102650957123181650.a, A021754, A021754.P98290156384513787.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -16, 86, -176, 105] [1, -31, 401, -2811, 11599, -28589, 40619, -30009, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -14, 64, -114, 63] [1, -31, 401, -2811, 11599, -28589, 40619, -30009, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -15, 75, -145, 84] [1, -31, 401, -2811, 11599, -28589, 40619, -30009, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021364

/-! ## A021364.P6549671419684790801

`2*A021424(n)-A021754(n)`
-/

namespace A021364.P6549671419684790801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021424 n - A021754 n

end

end A021364.P6549671419684790801

namespace A021364

/-- `2*A021424(n)-A021754(n)` -/
def P6549671419684790801.Spec : Prop :=
  ∀ n, P6549671419684790801.a n = A021364 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6549671419684790801.correct : P6549671419684790801.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P6549671419684790801.a, A021364.P13091299508581558463.a, A021424, A021424.P102650957123181650.a, A021754, A021754.P98290156384513787.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -16, 86, -176, 105] [1, -31, 401, -2811, 11599, -28589, 40619, -30009, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -14, 64, -114, 63] [1, -31, 401, -2811, 11599, -28589, 40619, -30009, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -15, 75, -145, 84] [1, -31, 401, -2811, 11599, -28589, 40619, -30009, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021364

/-! ## A021364.P14956530900162279115

`A016223(n+1)-A016212(n+1)`
-/

namespace A021364.P14956530900162279115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016223 (n + 1) - A016212 (n + 1)

end

end A021364.P14956530900162279115

namespace A021364

/-- `A016223(n+1)-A016212(n+1)` -/
def P14956530900162279115.Spec : Prop :=
  ∀ n, P14956530900162279115.a n = A021364 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14956530900162279115.correct : P14956530900162279115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P14956530900162279115.a, A021364.P13091299508581558463.a, A016212, A016212.P2905293140480455599.a, A016223, A016223.P164311373200678122.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 75, -145, 84] [1] [1, -15, 75, -145, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 39, -28] [1, -3] [1, -15, 75, -145, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 31, -21] [1, -4] [1, -15, 75, -145, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021364

/-! ## A021364.P3637780632270021577

`2*A021384(n)-A021604(n)`
-/

namespace A021364.P3637780632270021577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021384 n - A021604 n

end

end A021364.P3637780632270021577

namespace A021364

/-- `2*A021384(n)-A021604(n)` -/
def P3637780632270021577.Spec : Prop :=
  ∀ n, P3637780632270021577.a n = A021364 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3637780632270021577.correct : P3637780632270021577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021364, Nat.add_sub_cancel, A021364.P3637780632270021577.a, A021364.P13091299508581558463.a, A021384, A021384.P5643060835469474527.a, A021604, A021604.P1159854803239867497.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -18, 99, -202, 120] [1, -33, 444, -3182, 13269, -32817, 46606, -34368, 10080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -12, 51, -88, 48] [1, -33, 444, -3182, 13269, -32817, 46606, -34368, 10080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -15, 75, -145, 84] [1, -33, 444, -3182, 13269, -32817, 46606, -34368, 10080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021364

/-!
# A021368: Decimal expansion of 1/364.

The programs for A021368, the canonical program `A021368.P2847095819462443622` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021368 has offset 0).

The definition of A021368 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021368.anchor (n : ℕ) : A021368 n = ((10 ^ (n + 1) / 364 % 10 : ℕ) : ℤ)` in `Proof.A021.A021368`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021368.P8952595035747218279

`ogf((2x^2+5x^3-3x^4+5x^5)/(1-x+x^3-x^4))`
-/

namespace A021368.P8952595035747218279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 5, -3, 5] [1, -1, 0, 1, -1] n

end

end A021368.P8952595035747218279

namespace A021368

/-- `ogf((2x^2+5x^3-3x^4+5x^5)/(1-x+x^3-x^4))` -/
def P8952595035747218279.Spec : Prop :=
  ∀ n, P8952595035747218279.a n = A021368 n

/-- Found by the tactic `generating_function`. -/
theorem P8952595035747218279.correct : P8952595035747218279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021368, Nat.add_sub_cancel, A021368.P8952595035747218279.a, A021368.P2847095819462443622.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021368

/-! ## A021368.P2847095819462443622

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=7, a(4)=4, a(5)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021368

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P2847095819462443622.Spec : Prop :=
  ∀ n, P2847095819462443622.a n = A021368 n

theorem P2847095819462443622.correct : P2847095819462443622.Spec := by
  intro n
  simp only [A021368]

end A021368

/-!
# A021369: Decimal expansion of 1/365.

The programs for A021369, the canonical program `A021369.P5143674934198486522` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021369 has offset 0).

The definition of A021369 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021369.anchor (n : ℕ) : A021369 n = ((10 ^ (n + 1) / 365 % 10 : ℕ) : ℤ)` in `Proof.A021.A021369`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021369.P5143674934198486522

`9-a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=7, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021369

/-- `9-a(n-4)` -/
def P5143674934198486522.Spec : Prop :=
  ∀ n, P5143674934198486522.a n = A021369 n

theorem P5143674934198486522.correct : P5143674934198486522.Spec := by
  intro n
  simp only [A021369]

end A021369

/-!
# A021373: Decimal expansion of 1/369.

The programs for A021373, the canonical program `A021373.P2741823509569145316` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021373 has offset 0).

The definition of A021373 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021373.anchor (n : ℕ) : A021373 n = ((10 ^ (n + 1) / 369 % 10 : ℕ) : ℤ)` in `Proof.A021.A021373`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021373.P2741823509569145316

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=7, a(4)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021373

/-- `a(n-5)` -/
def P2741823509569145316.Spec : Prop :=
  ∀ n, (P2741823509569145316.a n : ℤ) = A021373 n

theorem P2741823509569145316.correct : P2741823509569145316.Spec := by
  intro n
  simp only [A021373]

end A021373

/-!
# A021374: Expansion of 1/((1-x)*(1-3*x)*(1-4*x)*(1-8*x)).

The programs for A021374, the canonical program `A021374.P3500286924474961342` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021374 has offset 0).

The definition of A021374 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+83x^2-164x^3+96x^4))` (program `A021374.P3500286924474961342`, by `A021374.P3500286924474961342.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021374.P3500286924474961342

`ogf(1/(1-16x+83x^2-164x^3+96x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021374

/-- `ogf(1/(1-16x+83x^2-164x^3+96x^4))` -/
def P3500286924474961342.Spec : Prop :=
  ∀ n, P3500286924474961342.a n = A021374 n

theorem P3500286924474961342.correct : P3500286924474961342.Spec := by
  intro n
  simp only [A021374]

end A021374

/-! ## A021374.P7587042195522585219

`∑[A016849(n)]`
-/

namespace A021374.P7587042195522585219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016849 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021374.P7587042195522585219

namespace A021374

/-- `∑[A016849(n)]` -/
def P7587042195522585219.Spec : Prop :=
  ∀ n, P7587042195522585219.a n = A021374 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7587042195522585219.correct : P7587042195522585219.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P7587042195522585219.f1, A021374.P7587042195522585219.a, A021374.P3500286924474961342.a, A016849, A016849.P812462295059179210.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -164, 96] [1] [1, -16, 83, -164, 96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 68, -96] [1] [1, -15, 68, -96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-! ## A021374.P13441942270320717338

`A016214(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021374.P13441942270320717338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 4 * a (n - 1)

end

end A021374.P13441942270320717338

namespace A021374

/-- `A016214(n)+4*a(n-1)` -/
def P13441942270320717338.Spec : Prop :=
  ∀ n, P13441942270320717338.a n = A021374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13441942270320717338.correct : P13441942270320717338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021374] [A021374.P13441942270320717338.a, A021374.P3500286924474961342.a] [A016214, A016214.P5556812510382951738.a]

end A021374

/-! ## A021374.P4736913936991670952

`A016208(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021374.P4736913936991670952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016208 n + 8 * a (n - 1)

end

end A021374.P4736913936991670952

namespace A021374

/-- `A016208(n)+8*a(n-1)` -/
def P4736913936991670952.Spec : Prop :=
  ∀ n, P4736913936991670952.a n = A021374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4736913936991670952.correct : P4736913936991670952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021374] [A021374.P4736913936991670952.a, A021374.P3500286924474961342.a] [A016208, A016208.P12265354449877673901.a]

end A021374

/-! ## A021374.P2389998989540968172

`A006096(n+3)+A006096(n+3)-A021044(n)`
-/

namespace A021374.P2389998989540968172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006096 (n + 3) + (A006096 (n + 3) - A021044 n)

end

end A021374.P2389998989540968172

namespace A021374

/-- `A006096(n+3)+A006096(n+3)-A021044(n)` -/
def P2389998989540968172.Spec : Prop :=
  ∀ n, P2389998989540968172.a n = A021374 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2389998989540968172.correct : P2389998989540968172.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P2389998989540968172.a, A021374.P3500286924474961342.a, A006096, A006096.P6894611748865664046.a, A021044, A021044.P7725288055420087983.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -15, 70, -120, 64] [1, -31, 393, -2649, 10350, -23904, 31712, -22016, 6144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 59, -94, 48] [1, -17, 96, -208, 128] [1, -31, 393, -2649, 10350, -23904, 31712, -22016, 6144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 70, -120, 64] [1, -16, 83, -164, 96] [1, -31, 393, -2649, 10350, -23904, 31712, -22016, 6144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-! ## A021374.P14455963342827780503

`(A021503(n)+A021354(n))/2`
-/

namespace A021374.P14455963342827780503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021503 n + A021354 n : ℚ) / 2

end

end A021374.P14455963342827780503

namespace A021374

/-- `(A021503(n)+A021354(n))/2` -/
def P14455963342827780503.Spec : Prop :=
  ∀ n, P14455963342827780503.a n = (A021374 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14455963342827780503.correct : P14455963342827780503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P14455963342827780503.a, A021374.P3500286924474961342.a, A021354, A021354.P14866241064526450960.a, A021503, A021503.P17777882166042042487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -14, 67, -126, 72] [1, -30, 374, -2524, 10041, -23942, 33072, -23904, 6912] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -12, 51, -88, 48] [1, -30, 374, -2524, 10041, -23942, 33072, -23904, 6912] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -16, 83, -164, 96] [1, -30, 374, -2524, 10041, -23942, 33072, -23904, 6912] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-! ## A021374.P13082694060892948055

`∑[(A025467(n)+A016277(n))/2]`
-/

namespace A021374.P13082694060892948055
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025467 n + A016277 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021374.P13082694060892948055

namespace A021374

/-- `∑[(A025467(n)+A016277(n))/2]` -/
def P13082694060892948055.Spec : Prop :=
  ∀ n, P13082694060892948055.a n = (A021374 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13082694060892948055.correct : P13082694060892948055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P13082694060892948055.f1, A021374.P13082694060892948055.a, A021374.P3500286924474961342.a, A016277, A016277.P16052130479154128871.a, A025467, A025467.P9708826209833724043.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 83, -164, 96] [1, -13, 46, -48] [1, -29, 337, -2027, 6814, -12776, 12288, -4608] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 98, -232, 192] [1, -11, 24] [1, -28, 309, -1718, 5096, -7680, 4608] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -13, 46, -48] [1, -15, 68, -96] [1, -28, 309, -1718, 5096, -7680, 4608] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-! ## A021374.P1944591069878059060

`A016224(n+1)-A016214(n+1)`
-/

namespace A021374.P1944591069878059060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016224 (n + 1) - A016214 (n + 1)

end

end A021374.P1944591069878059060

namespace A021374

/-- `A016224(n+1)-A016214(n+1)` -/
def P1944591069878059060.Spec : Prop :=
  ∀ n, P1944591069878059060.a n = A021374 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1944591069878059060.correct : P1944591069878059060.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P1944591069878059060.a, A021374.P3500286924474961342.a, A016214, A016214.P5556812510382951738.a, A016224, A016224.P11325149692284013813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -164, 96] [1] [1, -16, 83, -164, 96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 44, -32] [1, -3] [1, -16, 83, -164, 96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 35, -24] [1, -4] [1, -16, 83, -164, 96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-! ## A021374.P16359663167188970618

`2*A006096(n+3)-A021044(n)`
-/

namespace A021374.P16359663167188970618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006096 (n + 3) - A021044 n

end

end A021374.P16359663167188970618

namespace A021374

/-- `2*A006096(n+3)-A021044(n)` -/
def P16359663167188970618.Spec : Prop :=
  ∀ n, P16359663167188970618.a n = A021374 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16359663167188970618.correct : P16359663167188970618.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P16359663167188970618.a, A021374.P3500286924474961342.a, A006096, A006096.P6894611748865664046.a, A021044, A021044.P7725288055420087983.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -15, 70, -120, 64] [1, -31, 393, -2649, 10350, -23904, 31712, -22016, 6144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 59, -94, 48] [1, -17, 96, -208, 128] [1, -31, 393, -2649, 10350, -23904, 31712, -22016, 6144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 70, -120, 64] [1, -16, 83, -164, 96] [1, -31, 393, -2649, 10350, -23904, 31712, -22016, 6144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-! ## A021374.P9661049032457805774

`2*A021404(n)-A021674(n)`
-/

namespace A021374.P9661049032457805774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021404 n - A021674 n

end

end A021374.P9661049032457805774

namespace A021374

/-- `2*A021404(n)-A021674(n)` -/
def P9661049032457805774.Spec : Prop :=
  ∀ n, P9661049032457805774.a n = A021374 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9661049032457805774.correct : P9661049032457805774.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021374, Nat.add_sub_cancel, A021374.P9661049032457805774.a, A021374.P3500286924474961342.a, A021404, A021404.P3032887642216013212.a, A021674, A021674.P12620095654012294151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -20, 115, -240, 144] [1, -36, 518, -3904, 16905, -43004, 62352, -46656, 13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 179, -444, 288] [1, -12, 51, -88, 48] [1, -36, 518, -3904, 16905, -43004, 62352, -46656, 13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -16, 83, -164, 96] [1, -36, 518, -3904, 16905, -43004, 62352, -46656, 13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021374

/-!
# A021379: Expansion of 1/((1-x)*(1-3*x)*(1-4*x)*(1-9*x)).

The programs for A021379, the canonical program `A021379.P12839643759343790784` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021379 has offset 0).

The definition of A021379 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+91x^2-183x^3+108x^4))` (program `A021379.P12839643759343790784`, by `A021379.P12839643759343790784.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021379.P12839643759343790784

`ogf(1/(1-17x+91x^2-183x^3+108x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021379

/-- `ogf(1/(1-17x+91x^2-183x^3+108x^4))` -/
def P12839643759343790784.Spec : Prop :=
  ∀ n, P12839643759343790784.a n = A021379 n

theorem P12839643759343790784.correct : P12839643759343790784.Spec := by
  intro n
  simp only [A021379]

end A021379

/-! ## A021379.P2843175501737389197

`∑[A016909(n)]`
-/

namespace A021379.P2843175501737389197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021379.P2843175501737389197

namespace A021379

/-- `∑[A016909(n)]` -/
def P2843175501737389197.Spec : Prop :=
  ∀ n, P2843175501737389197.a n = A021379 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2843175501737389197.correct : P2843175501737389197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021379, Nat.add_sub_cancel, A021379.P2843175501737389197.f1, A021379.P2843175501737389197.a, A021379.P12839643759343790784.a, A016909, A016909.P4694015933510336226.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 91, -183, 108] [1] [1, -17, 91, -183, 108] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 75, -108] [1] [1, -16, 75, -108] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021379

/-! ## A021379.P4325940327769384086

`A002451(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021379.P4325940327769384086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002451 n + 3 * a (n - 1)

end

end A021379.P4325940327769384086

namespace A021379

/-- `A002451(n)+3*a(n-1)` -/
def P4325940327769384086.Spec : Prop :=
  ∀ n, P4325940327769384086.a n = A021379 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4325940327769384086.correct : P4325940327769384086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021379] [A021379.P4325940327769384086.a, A021379.P12839643759343790784.a] [A002451, A002451.P3369278863301505239.a]

end A021379

/-! ## A021379.P11196020507907820916

`2*A021084(n)-A021048(n)`
-/

namespace A021379.P11196020507907820916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021084 n - A021048 n

end

end A021379.P11196020507907820916

namespace A021379

/-- `2*A021084(n)-A021048(n)` -/
def P11196020507907820916.Spec : Prop :=
  ∀ n, P11196020507907820916.a n = A021379 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11196020507907820916.correct : P11196020507907820916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021379, Nat.add_sub_cancel, A021379.P11196020507907820916.a, A021379.P12839643759343790784.a, A021048, A021048.P10855668712314099658.a, A021084, A021084.P18326648266188707244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -15, 65, -105, 54] [1, -32, 411, -2758, 10607, -23988, 31149, -21222, 5832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -16, 78, -144, 81] [1, -32, 411, -2758, 10607, -23988, 31149, -21222, 5832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 65, -105, 54] [1, -17, 91, -183, 108] [1, -32, 411, -2758, 10607, -23988, 31149, -21222, 5832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021379

/-! ## A021379.P1333149739937553726

`A016909(A000007(n)+n)+a(n-1)` with `a(0)=1`
-/

namespace A021379.P1333149739937553726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016909 (A000007 n + (n : ℤ)).toNat + a (n - 1)

end

end A021379.P1333149739937553726

namespace A021379

/-- `A016909(A000007(n)+n)+a(n-1)` -/
def P1333149739937553726.Spec : Prop :=
  ∀ n, P1333149739937553726.a n = A021379 n

end A021379

/-! ## A021379.P13427141868636713048

`A021454(n)+A021454(n)-A021772(n)`
-/

namespace A021379.P13427141868636713048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021454 n + (A021454 n - A021772 n)

end

end A021379.P13427141868636713048

namespace A021379

/-- `A021454(n)+A021454(n)-A021772(n)` -/
def P13427141868636713048.Spec : Prop :=
  ∀ n, P13427141868636713048.a n = A021379 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13427141868636713048.correct : P13427141868636713048.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021379, Nat.add_sub_cancel, A021379.P13427141868636713048.a, A021379.P12839643759343790784.a, A021454, A021454.P13458891443214044424.a, A021772, A021772.P6663284415815659963.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -18, 104, -222, 135] [1, -35, 501, -3811, 16775, -43473, 64143, -48681, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -16, 78, -144, 81] [1, -35, 501, -3811, 16775, -43473, 64143, -48681, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -17, 91, -183, 108] [1, -35, 501, -3811, 16775, -43473, 64143, -48681, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021379

/-! ## A021379.P12782537499444269972

`2*A021454(n)-A021772(n)`
-/

namespace A021379.P12782537499444269972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021454 n - A021772 n

end

end A021379.P12782537499444269972

namespace A021379

/-- `2*A021454(n)-A021772(n)` -/
def P12782537499444269972.Spec : Prop :=
  ∀ n, P12782537499444269972.a n = A021379 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12782537499444269972.correct : P12782537499444269972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021379, Nat.add_sub_cancel, A021379.P12782537499444269972.a, A021379.P12839643759343790784.a, A021454, A021454.P13458891443214044424.a, A021772, A021772.P6663284415815659963.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -18, 104, -222, 135] [1, -35, 501, -3811, 16775, -43473, 64143, -48681, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -16, 78, -144, 81] [1, -35, 501, -3811, 16775, -43473, 64143, -48681, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -17, 91, -183, 108] [1, -35, 501, -3811, 16775, -43473, 64143, -48681, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021379

/-! ## A021379.P8650016992277741424

`A021544(n)+A021634(n)-A028039(n)`
-/

namespace A021379.P8650016992277741424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021544 n + (A021634 n - A028039 n)

end

end A021379.P8650016992277741424

namespace A021379

/-- `A021544(n)+A021634(n)-A028039(n)` -/
def P8650016992277741424.Spec : Prop :=
  ∀ n, P8650016992277741424.a n = A021379 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8650016992277741424.correct : P8650016992277741424.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021379, Nat.add_sub_cancel, A021379.P8650016992277741424.a, A021379.P12839643759343790784.a, A021544, A021544.P1947391946574971869.a, A021634, A021634.P16953132023550520285.a, A028039, A028039.P11649914112226270183.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -19, 119, -269, 168] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -13, 47, -59, 24] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -15, 75, -145, 84] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -17, 91, -183, 108] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021379

/-!
# A021382: Decimal expansion of 1/378.

The programs for A021382, the canonical program `A021382.P16065250567674798373` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021382 has offset 0).

The definition of A021382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021382.P16065250567674798373

`xor(3, xor(a(n-2), a(n-4)))` with `a(0)=0, a(1)=0, a(2)=2, a(3)=6, a(4)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021382

/-- `xor(3, xor(a(n-2), a(n-4)))` -/
def P16065250567674798373.Spec : Prop :=
  ∀ n, (P16065250567674798373.a n : ℤ) = A021382 n

theorem P16065250567674798373.correct : P16065250567674798373.Spec := by
  intro n
  simp only [A021382]

end A021382

/-!
# A021384: Expansion of 1/((1-x)(1-3x)(1-4x)(1-10x)).

The programs for A021384, the canonical program `A021384.P5643060835469474527` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021384 has offset 0).

The definition of A021384 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+99x^2-202x^3+120x^4))` (program `A021384.P5643060835469474527`, by `A021384.P5643060835469474527.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021384.P5643060835469474527

`ogf(1/(1-18x+99x^2-202x^3+120x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021384

/-- `ogf(1/(1-18x+99x^2-202x^3+120x^4))` -/
def P5643060835469474527.Spec : Prop :=
  ∀ n, P5643060835469474527.a n = A021384 n

theorem P5643060835469474527.correct : P5643060835469474527.Spec := by
  intro n
  simp only [A021384]

end A021384

/-! ## A021384.P6289636504534353529

`(10^(n+3)-21*4^(n+3)+27*3^(n+3)-7)/378`
-/

namespace A021384.P6289636504534353529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (21 * 4 ^ (n + 3) : ℤ) + (27 * 3 ^ (n + 3) : ℤ) - 7 : ℚ) / 378

end

end A021384.P6289636504534353529

namespace A021384

/-- `(10^(n+3)-21*4^(n+3)+27*3^(n+3)-7)/378` -/
def P6289636504534353529.Spec : Prop :=
  ∀ n, P6289636504534353529.a n = (A021384 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6289636504534353529.correct : P6289636504534353529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P6289636504534353529.a, A021384.P5643060835469474527.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021384

/-! ## A021384.P5325917468494992297

`∑[A016981(n)]`
-/

namespace A021384.P5325917468494992297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016981 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021384.P5325917468494992297

namespace A021384

/-- `∑[A016981(n)]` -/
def P5325917468494992297.Spec : Prop :=
  ∀ n, P5325917468494992297.a n = A021384 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5325917468494992297.correct : P5325917468494992297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P5325917468494992297.f1, A021384.P5325917468494992297.a, A021384.P5643060835469474527.a, A016981, A016981.P17017557752430919804.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 99, -202, 120] [1] [1, -18, 99, -202, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 82, -120] [1] [1, -17, 82, -120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021384

/-! ## A021384.P1605973028440029627

`2*A021092(n)-A021049(n)`
-/

namespace A021384.P1605973028440029627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021092 n - A021049 n

end

end A021384.P1605973028440029627

namespace A021384

/-- `2*A021092(n)-A021049(n)` -/
def P1605973028440029627.Spec : Prop :=
  ∀ n, P1605973028440029627.a n = A021384 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1605973028440029627.correct : P1605973028440029627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P1605973028440029627.a, A021384.P5643060835469474527.a, A021049, A021049.P12472805449362523376.a, A021092, A021092.P7941050826969412147.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -16, 71, -116, 60] [1, -34, 458, -3180, 12529, -28826, 37892, -26040, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -17, 85, -159, 90] [1, -34, 458, -3180, 12529, -28826, 37892, -26040, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 71, -116, 60] [1, -18, 99, -202, 120] [1, -34, 458, -3180, 12529, -28826, 37892, -26040, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021384

/-! ## A021384.P2110325104021228909

`2*A021464(n)-A021774(n)`
-/

namespace A021384.P2110325104021228909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021464 n - A021774 n

end

end A021384.P2110325104021228909

namespace A021384

/-- `2*A021464(n)-A021774(n)` -/
def P2110325104021228909.Spec : Prop :=
  ∀ n, P2110325104021228909.a n = A021384 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2110325104021228909.correct : P2110325104021228909.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P2110325104021228909.a, A021384.P5643060835469474527.a, A021464, A021464.P15147923074116986162.a, A021774, A021774.P1059246052225354503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -19, 113, -245, 150] [1, -37, 554, -4362, 19705, -52061, 77900, -59700, 18000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 129, -310, 200] [1, -17, 85, -159, 90] [1, -37, 554, -4362, 19705, -52061, 77900, -59700, 18000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -18, 99, -202, 120] [1, -37, 554, -4362, 19705, -52061, 77900, -59700, 18000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021384

/-! ## A021384.P16184210736680711670

`A021604(n)+A021604(n)-A028040(n)`
-/

namespace A021384.P16184210736680711670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021604 n + (A021604 n - A028040 n)

end

end A021384.P16184210736680711670

namespace A021384

/-- `A021604(n)+A021604(n)-A028040(n)` -/
def P16184210736680711670.Spec : Prop :=
  ∀ n, P16184210736680711670.a n = A021384 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16184210736680711670.correct : P16184210736680711670.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P16184210736680711670.a, A021384.P5643060835469474527.a, A021604, A021604.P1159854803239867497.a, A028040, A028040.P15922013713485264157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -21, 141, -331, 210] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -15, 57, -73, 30] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -18, 99, -202, 120] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021384

/-! ## A021384.P11539415709373925478

`2*A021604(n)-A028040(n)`
-/

namespace A021384.P11539415709373925478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021604 n - A028040 n

end

end A021384.P11539415709373925478

namespace A021384

/-- `2*A021604(n)-A028040(n)` -/
def P11539415709373925478.Spec : Prop :=
  ∀ n, P11539415709373925478.a n = A021384 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11539415709373925478.correct : P11539415709373925478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P11539415709373925478.a, A021384.P5643060835469474527.a, A021604, A021604.P1159854803239867497.a, A028040, A028040.P15922013713485264157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -21, 141, -331, 210] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -15, 57, -73, 30] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -18, 99, -202, 120] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021384

/-! ## A021384.P17289453855959954398

`A016225(n+1)-A016215(n+1)`
-/

namespace A021384.P17289453855959954398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016225 (n + 1) - A016215 (n + 1)

end

end A021384.P17289453855959954398

namespace A021384

/-- `A016225(n+1)-A016215(n+1)` -/
def P17289453855959954398.Spec : Prop :=
  ∀ n, P17289453855959954398.a n = A021384 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17289453855959954398.correct : P17289453855959954398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021384, Nat.add_sub_cancel, A021384.P17289453855959954398.a, A021384.P5643060835469474527.a, A016215, A016215.P9365550559352683158.a, A016225, A016225.P13761311199362023966.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 99, -202, 120] [1] [1, -18, 99, -202, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 54, -40] [1, -3] [1, -18, 99, -202, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 43, -30] [1, -4] [1, -18, 99, -202, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021384

/-!
# A021388: Decimal expansion of 1/384.

The programs for A021388, the canonical program `A021388.P2281994502565264326` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021388 has offset 0).

The definition of A021388 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021388.anchor (n : ℕ) : A021388 n = ((10 ^ (n + 1) / 384 % 10 : ℕ) : ℤ)` in `Proof.A021.A021388`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021388.P5750639199603165095

`ogf((2x^2+4x^3-6x^4+4x^5-3x^6+5x^7)/(1-x))`
-/

namespace A021388.P5750639199603165095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 4, -6, 4, -3, 5] [1, -1] n

end

end A021388.P5750639199603165095

namespace A021388

/-- `ogf((2x^2+4x^3-6x^4+4x^5-3x^6+5x^7)/(1-x))` -/
def P5750639199603165095.Spec : Prop :=
  ∀ n, P5750639199603165095.a n = A021388 n

/-- Found by the tactic `generating_function`. -/
theorem P5750639199603165095.correct : P5750639199603165095.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021388, Nat.add_sub_cancel, A021388.P5750639199603165095.a, A021388.P2281994502565264326.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021388

/-! ## A021388.P2281994502565264326

`a(n-1)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=6, a(4)=0, a(5)=4, a(6)=1, a(7)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021388

/-- `a(n-1)` -/
def P2281994502565264326.Spec : Prop :=
  ∀ n, (P2281994502565264326.a n : ℤ) = A021388 n

theorem P2281994502565264326.correct : P2281994502565264326.Spec := by
  intro n
  simp only [A021388]

end A021388

/-!
# A021389: Decimal expansion of 1/385.

The programs for A021389, the canonical program `A021389.P6483952865592169804` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021389 has offset 0).

The definition of A021389 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021389.anchor (n : ℕ) : A021389 n = ((10 ^ (n + 1) / 385 % 10 : ℕ) : ℤ)` in `Proof.A021.A021389`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021389.P6483952865592169804

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021389

/-- `9-a(n-3)` -/
def P6483952865592169804.Spec : Prop :=
  ∀ n, P6483952865592169804.a n = A021389 n

theorem P6483952865592169804.correct : P6483952865592169804.Spec := by
  intro n
  simp only [A021389]

end A021389

/-!
# A021394: Expansion of 1/((1-x)(1-3x)(1-4x)(1-11x)).

The programs for A021394, the canonical program `A021394.P4011665387219565409` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021394 has offset 0).

The definition of A021394 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+107x^2-221x^3+132x^4))` (program `A021394.P4011665387219565409`, by `A021394.P4011665387219565409.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021394.P4011665387219565409

`ogf(1/(1-19x+107x^2-221x^3+132x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021394

/-- `ogf(1/(1-19x+107x^2-221x^3+132x^4))` -/
def P4011665387219565409.Spec : Prop :=
  ∀ n, P4011665387219565409.a n = A021394 n

theorem P4011665387219565409.correct : P4011665387219565409.Spec := by
  intro n
  simp only [A021394]

end A021394

/-! ## A021394.P12316072186541631260

`∑[A017065(n)]`
-/

namespace A021394.P12316072186541631260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021394.P12316072186541631260

namespace A021394

/-- `∑[A017065(n)]` -/
def P12316072186541631260.Spec : Prop :=
  ∀ n, P12316072186541631260.a n = A021394 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12316072186541631260.correct : P12316072186541631260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021394, Nat.add_sub_cancel, A021394.P12316072186541631260.f1, A021394.P12316072186541631260.a, A021394.P4011665387219565409.a, A017065, A017065.P16261294259500469655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 107, -221, 132] [1] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 89, -132] [1] [1, -18, 89, -132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021394

/-! ## A021394.P7771420809357095150

`A016226(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021394.P7771420809357095150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016226 n + 3 * a (n - 1)

end

end A021394.P7771420809357095150

namespace A021394

/-- `A016226(n)+3*a(n-1)` -/
def P7771420809357095150.Spec : Prop :=
  ∀ n, P7771420809357095150.a n = A021394 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7771420809357095150.correct : P7771420809357095150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021394] [A021394.P7771420809357095150.a, A021394.P4011665387219565409.a] [A016226, A016226.P15509650281909040958.a]

end A021394

/-! ## A021394.P15355888528840594636

`A016208(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A021394.P15355888528840594636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016208 n + 11 * a (n - 1)

end

end A021394.P15355888528840594636

namespace A021394

/-- `A016208(n)+11*a(n-1)` -/
def P15355888528840594636.Spec : Prop :=
  ∀ n, P15355888528840594636.a n = A021394 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15355888528840594636.correct : P15355888528840594636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021394] [A021394.P15355888528840594636.a, A021394.P4011665387219565409.a] [A016208, A016208.P12265354449877673901.a]

end A021394

/-! ## A021394.P11923462248276239655

`2*A021094(n)-A021054(n)`
-/

namespace A021394.P11923462248276239655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021094 n - A021054 n

end

end A021394.P11923462248276239655

namespace A021394

/-- `2*A021094(n)-A021054(n)` -/
def P11923462248276239655.Spec : Prop :=
  ∀ n, P11923462248276239655.a n = A021394 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11923462248276239655.correct : P11923462248276239655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021394, Nat.add_sub_cancel, A021394.P11923462248276239655.a, A021394.P4011665387219565409.a, A021054, A021054.P14000400931807523759.a, A021094, A021094.P4765106529237059451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -17, 77, -127, 66] [1, -36, 507, -3630, 14607, -34104, 45293, -31350, 8712] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -18, 92, -174, 99] [1, -36, 507, -3630, 14607, -34104, 45293, -31350, 8712] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 77, -127, 66] [1, -19, 107, -221, 132] [1, -36, 507, -3630, 14607, -34104, 45293, -31350, 8712] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021394

/-! ## A021394.P12818503007031464922

`2*A021474(n)-A021784(n)`
-/

namespace A021394.P12818503007031464922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021474 n - A021784 n

end

end A021394.P12818503007031464922

namespace A021394

/-- `2*A021474(n)-A021784(n)` -/
def P12818503007031464922.Spec : Prop :=
  ∀ n, P12818503007031464922.a n = A021394 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12818503007031464922.correct : P12818503007031464922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021394, Nat.add_sub_cancel, A021394.P12818503007031464922.a, A021394.P4011665387219565409.a, A021474, A021474.P1153325411045422694.a, A021784, A021784.P2890425032740243851.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -20, 122, -268, 165] [1, -39, 609, -4947, 22863, -61413, 92987, -71841, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -18, 92, -174, 99] [1, -39, 609, -4947, 22863, -61413, 92987, -71841, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -19, 107, -221, 132] [1, -39, 609, -4947, 22863, -61413, 92987, -71841, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021394

/-! ## A021394.P15393196033141369876

`A016226(n)+A017065(n)-A016216(n)`
-/

namespace A021394.P15393196033141369876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016226 n + (A017065 n - A016216 n)

end

end A021394.P15393196033141369876

namespace A021394

/-- `A016226(n)+A017065(n)-A016216(n)` -/
def P15393196033141369876.Spec : Prop :=
  ∀ n, P15393196033141369876.a n = A021394 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15393196033141369876.correct : P15393196033141369876.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021394, Nat.add_sub_cancel, A021394.P15393196033141369876.a, A021394.P4011665387219565409.a, A016216, A016216.P16162817680465499595.a, A016226, A016226.P15509650281909040958.a, A017065, A017065.P16261294259500469655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 107, -221, 132] [1] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 89, -132] [1, -1] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 59, -44] [1, -3] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 47, -33] [1, -4] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021394

/-! ## A021394.P4110406726827949441

`A016226(n+1)-A016216(n+1)`
-/

namespace A021394.P4110406726827949441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016226 (n + 1) - A016216 (n + 1)

end

end A021394.P4110406726827949441

namespace A021394

/-- `A016226(n+1)-A016216(n+1)` -/
def P4110406726827949441.Spec : Prop :=
  ∀ n, P4110406726827949441.a n = A021394 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4110406726827949441.correct : P4110406726827949441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021394, Nat.add_sub_cancel, A021394.P4110406726827949441.a, A021394.P4011665387219565409.a, A016216, A016216.P16162817680465499595.a, A016226, A016226.P15509650281909040958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 107, -221, 132] [1] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 59, -44] [1, -3] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 47, -33] [1, -4] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021394

/-! ## A021394.P15784774195077514833

`(A017065(n+1)-A016226(n+1))/2`
-/

namespace A021394.P15784774195077514833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017065 (n + 1) - A016226 (n + 1) : ℚ) / 2

end

end A021394.P15784774195077514833

namespace A021394

/-- `(A017065(n+1)-A016226(n+1))/2` -/
def P15784774195077514833.Spec : Prop :=
  ∀ n, P15784774195077514833.a n = (A021394 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15784774195077514833.correct : P15784774195077514833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021394, Nat.add_sub_cancel, A021394.P15784774195077514833.a, A021394.P4011665387219565409.a, A016226, A016226.P15509650281909040958.a, A017065, A017065.P16261294259500469655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 107, -221, 132] [1] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -18, 89, -132] [1, -1] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 59, -44] [1, -3] [1, -19, 107, -221, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021394

