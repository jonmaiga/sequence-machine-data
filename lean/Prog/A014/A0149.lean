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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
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
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A014900: a(1)=1, a(n) = 17*a(n-1) + n.

The programs for A014900, the canonical program `A014900.P8917502682770489810` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014900 has offset 1).

The definition of A014900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `17*a(n-1)+n+1` (program `A014900.P8917502682770489810`, by `A014900.P8917502682770489810.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014900.P12075330072723463036

`ogf(1/(1-19x+35x^2-17x^3))`
-/

namespace A014900.P12075330072723463036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -19, 35, -17] n

end

end A014900.P12075330072723463036

namespace A014900

/-- `ogf(1/(1-19x+35x^2-17x^3))` -/
def P12075330072723463036.Spec : Prop :=
  ∀ n, P12075330072723463036.a n = A014900 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12075330072723463036.correct : P12075330072723463036.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014900, Nat.add_sub_cancel, A014900.P12075330072723463036.a, A014900.P8917502682770489810.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014900

/-! ## A014900.P8917502682770489810

`17*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014900

/-- `17*a(n-1)+n+1` -/
def P8917502682770489810.Spec : Prop :=
  ∀ n, (P8917502682770489810.a n : ℤ) = A014900 (n + 1)

theorem P8917502682770489810.correct : P8917502682770489810.Spec := by
  intro n
  simp only [A014900, Nat.add_sub_cancel]

end A014900

/-! ## A014900.P9601519565806545363

`(17^(n+2)-16*(n+1)-17)/256`
-/

namespace A014900.P9601519565806545363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((17 ^ (n + 2) : ℤ) - (16 * (n + 1) : ℤ) - 17 : ℚ) / 256

end

end A014900.P9601519565806545363

namespace A014900

/-- `(17^(n+2)-16*(n+1)-17)/256` -/
def P9601519565806545363.Spec : Prop :=
  ∀ n, P9601519565806545363.a n = (A014900 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9601519565806545363.correct : P9601519565806545363.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014900, Nat.add_sub_cancel, A014900.P9601519565806545363.a, A014900.P8917502682770489810.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014900, Nat.add_sub_cancel, A014900.P9601519565806545363.a, A014900.P8917502682770489810.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014900

/-! ## A014900.P9607753165488970610

`∑[∑[or(1, 17^n)]]`
-/

namespace A014900.P9607753165488970610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (17 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P9607753165488970610

namespace A014900

/-- `∑[∑[or(1, 17^n)]]` -/
def P9607753165488970610.Spec : Prop :=
  ∀ n, (P9607753165488970610.a n : ℤ) = A014900 (n + 1)

end A014900

/-! ## A014900.P7107518053696206912

`∑[∑[17^and(n, n)]]`
-/

namespace A014900.P7107518053696206912
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 ^ Nat.land n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P7107518053696206912

namespace A014900

/-- `∑[∑[17^and(n, n)]]` -/
def P7107518053696206912.Spec : Prop :=
  ∀ n, (P7107518053696206912.a n : ℤ) = A014900 (n + 1)

end A014900

/-! ## A014900.P17088066129247639502

`∑[∑[record[17^col(n)]]]`
-/

namespace A014900.P17088066129247639502
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 ^ SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P17088066129247639502

namespace A014900

/-- `∑[∑[record[17^col(n)]]]` -/
def P17088066129247639502.Spec : Prop :=
  ∀ n, (P17088066129247639502.a n : ℤ) = A014900 (n + 1)

end A014900

/-! ## A014900.P2411790733983461123

`∑[ogf(1/(1-18x+17x^2))]`
-/

namespace A014900.P2411790733983461123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -18, 17] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P2411790733983461123

namespace A014900

/-- `∑[ogf(1/(1-18x+17x^2))]` -/
def P2411790733983461123.Spec : Prop :=
  ∀ n, P2411790733983461123.a n = A014900 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2411790733983461123.correct : P2411790733983461123.Spec := by
  sequence_tactic Tactics.keepers_merged [A014900] [A014900.P2411790733983461123.f1, A014900.P2411790733983461123.a, A014900.P8917502682770489810.a] []

end A014900

/-! ## A014900.P1665217274942980929

`∑[∑[17*a(n-1)]]` with `a(0)=1`
-/

namespace A014900.P1665217274942980929
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  17 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P1665217274942980929

namespace A014900

/-- `∑[∑[17*a(n-1)]]` -/
def P1665217274942980929.Spec : Prop :=
  ∀ n, (P1665217274942980929.a n : ℤ) = A014900 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1665217274942980929.correct : P1665217274942980929.Spec := by
  sequence_tactic Tactics.keepers_merged [A014900] [A014900.P1665217274942980929.f2, A014900.P1665217274942980929.f1, A014900.P1665217274942980929.a, A014900.P8917502682770489810.a] []

end A014900

/-! ## A014900.P15680942778374255264

`∑[∑[A001026(n)]]`
-/

namespace A014900.P15680942778374255264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001026 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P15680942778374255264

namespace A014900

/-- `∑[∑[A001026(n)]]` -/
def P15680942778374255264.Spec : Prop :=
  ∀ n, P15680942778374255264.a n = A014900 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15680942778374255264.correct : P15680942778374255264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014900] [A014900.P15680942778374255264.f2, A014900.P15680942778374255264.f1, A014900.P15680942778374255264.a, A014900.P8917502682770489810.a] [A001026, A001026.P13069715525042150975.a]

end A014900

/-! ## A014900.P2617784611586200813

`∑[A091045(n+1)]`
-/

namespace A014900.P2617784611586200813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014900.P2617784611586200813

namespace A014900

/-- `∑[A091045(n+1)]` -/
def P2617784611586200813.Spec : Prop :=
  ∀ n, P2617784611586200813.a n = A014900 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2617784611586200813.correct : P2617784611586200813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014900] [A014900.P2617784611586200813.f1, A014900.P2617784611586200813.a, A014900.P8917502682770489810.a] [A091045, A091045.P15395158808128165981.a]

end A014900

/-!
# A014901: a(1)=1, a(n) = 18*a(n-1) + n.

The programs for A014901, the canonical program `A014901.P9583659100584473357` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014901 has offset 1).

The definition of A014901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `18*a(n-1)+n+1` (program `A014901.P9583659100584473357`, by `A014901.P9583659100584473357.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014901.P14788493489068054451

`ogf(1/(1-20x+37x^2-18x^3))`
-/

namespace A014901.P14788493489068054451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -20, 37, -18] n

end

end A014901.P14788493489068054451

namespace A014901

/-- `ogf(1/(1-20x+37x^2-18x^3))` -/
def P14788493489068054451.Spec : Prop :=
  ∀ n, P14788493489068054451.a n = A014901 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14788493489068054451.correct : P14788493489068054451.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014901, Nat.add_sub_cancel, A014901.P14788493489068054451.a, A014901.P9583659100584473357.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014901

/-! ## A014901.P9583659100584473357

`18*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014901

/-- `18*a(n-1)+n+1` -/
def P9583659100584473357.Spec : Prop :=
  ∀ n, (P9583659100584473357.a n : ℤ) = A014901 (n + 1)

theorem P9583659100584473357.correct : P9583659100584473357.Spec := by
  intro n
  simp only [A014901, Nat.add_sub_cancel]

end A014901

/-! ## A014901.P5511390214211633106

`(18^(n+2)-17*(n+1)-18)/289`
-/

namespace A014901.P5511390214211633106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((18 ^ (n + 2) : ℤ) - (17 * (n + 1) : ℤ) - 18 : ℚ) / 289

end

end A014901.P5511390214211633106

namespace A014901

/-- `(18^(n+2)-17*(n+1)-18)/289` -/
def P5511390214211633106.Spec : Prop :=
  ∀ n, P5511390214211633106.a n = (A014901 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5511390214211633106.correct : P5511390214211633106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014901, Nat.add_sub_cancel, A014901.P5511390214211633106.a, A014901.P9583659100584473357.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014901, Nat.add_sub_cancel, A014901.P5511390214211633106.a, A014901.P9583659100584473357.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014901

/-! ## A014901.P2312305861063033172

`∑[∑[18^(n%81)]]`
-/

namespace A014901.P2312305861063033172
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 ^ (n % 81)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P2312305861063033172

namespace A014901

/-- `∑[∑[18^(n%81)]]` -/
def P2312305861063033172.Spec : Prop :=
  ∀ n, (P2312305861063033172.a n : ℤ) = A014901 (n + 1)

end A014901

/-! ## A014901.P2168849191322212092

`∑[ogf(1/(1-19x+18x^2))]`
-/

namespace A014901.P2168849191322212092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -19, 18] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P2168849191322212092

namespace A014901

/-- `∑[ogf(1/(1-19x+18x^2))]` -/
def P2168849191322212092.Spec : Prop :=
  ∀ n, P2168849191322212092.a n = A014901 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2168849191322212092.correct : P2168849191322212092.Spec := by
  sequence_tactic Tactics.keepers_merged [A014901] [A014901.P2168849191322212092.f1, A014901.P2168849191322212092.a, A014901.P9583659100584473357.a] []

end A014901

/-! ## A014901.P10402270442765958026

`∑[∑[18*a(n-1)]]` with `a(0)=1`
-/

namespace A014901.P10402270442765958026
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  18 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P10402270442765958026

namespace A014901

/-- `∑[∑[18*a(n-1)]]` -/
def P10402270442765958026.Spec : Prop :=
  ∀ n, (P10402270442765958026.a n : ℤ) = A014901 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10402270442765958026.correct : P10402270442765958026.Spec := by
  sequence_tactic Tactics.keepers_merged [A014901] [A014901.P10402270442765958026.f2, A014901.P10402270442765958026.f1, A014901.P10402270442765958026.a, A014901.P9583659100584473357.a] []

end A014901

/-! ## A014901.P2526156506973910518

`∑[∑[A001027(n)]]`
-/

namespace A014901.P2526156506973910518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001027 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P2526156506973910518

namespace A014901

/-- `∑[∑[A001027(n)]]` -/
def P2526156506973910518.Spec : Prop :=
  ∀ n, P2526156506973910518.a n = A014901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2526156506973910518.correct : P2526156506973910518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014901] [A014901.P2526156506973910518.f2, A014901.P2526156506973910518.f1, A014901.P2526156506973910518.a, A014901.P9583659100584473357.a] [A001027, A001027.P8202857041892658342.a]

end A014901

/-! ## A014901.P9441855604507603785

`∑[A218721(n+1)]`
-/

namespace A014901.P9441855604507603785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218721 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P9441855604507603785

namespace A014901

/-- `∑[A218721(n+1)]` -/
def P9441855604507603785.Spec : Prop :=
  ∀ n, P9441855604507603785.a n = A014901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9441855604507603785.correct : P9441855604507603785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014901] [A014901.P9441855604507603785.f1, A014901.P9441855604507603785.a, A014901.P9583659100584473357.a] [A218721, A218721.P2985229699141569824.a]

end A014901

/-! ## A014901.P15943605674741396949

`∑[∑[A017958(2*n)]]`
-/

namespace A014901.P15943605674741396949
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017958 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P15943605674741396949

namespace A014901

/-- `∑[∑[A017958(2*n)]]` -/
def P15943605674741396949.Spec : Prop :=
  ∀ n, P15943605674741396949.a n = A014901 (n + 1)

end A014901

/-! ## A014901.P15647530637239151767

`∑[∑[A017959(2*n)]]`
-/

namespace A014901.P15647530637239151767
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017959 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014901.P15647530637239151767

namespace A014901

/-- `∑[∑[A017959(2*n)]]` -/
def P15647530637239151767.Spec : Prop :=
  ∀ n, P15647530637239151767.a n = A014901 (n + 1)

end A014901

/-!
# A014902: Inverse of 893rd cyclotomic polynomial.

The programs for A014902, there is no canonical definition to state claims against.
-/

/-! ## A014902.P6191821535605841487

`A015795(n)*A033999(n)`
-/

namespace A014902.P6191821535605841487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015795 n * A033999 n

end

end A014902.P6191821535605841487

/-! ## A014902.P12736074373291438007

`A014416(A339166(n+1))`
-/

namespace A014902.P12736074373291438007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014416 (A339166 (n + 1)).toNat

end

end A014902.P12736074373291438007

/-! ## A014902.P5277420014335321801

`A016068(A225859(n+2))`
-/

namespace A014902.P5277420014335321801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016068 (A225859 (n + 2)).toNat

end

end A014902.P5277420014335321801

/-!
# A014903: a(1)=1, a(n) = 19*a(n-1) + n.

The programs for A014903, the canonical program `A014903.P8279200092401391609` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014903 has offset 1).

The definition of A014903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `19*a(n-1)+n+1` (program `A014903.P8279200092401391609`, by `A014903.P8279200092401391609.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014903.P13538007939144164425

`ogf(1/(1-21x+39x^2-19x^3))`
-/

namespace A014903.P13538007939144164425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -21, 39, -19] n

end

end A014903.P13538007939144164425

namespace A014903

/-- `ogf(1/(1-21x+39x^2-19x^3))` -/
def P13538007939144164425.Spec : Prop :=
  ∀ n, P13538007939144164425.a n = A014903 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13538007939144164425.correct : P13538007939144164425.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014903, Nat.add_sub_cancel, A014903.P13538007939144164425.a, A014903.P8279200092401391609.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014903

/-! ## A014903.P8279200092401391609

`19*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014903

/-- `19*a(n-1)+n+1` -/
def P8279200092401391609.Spec : Prop :=
  ∀ n, (P8279200092401391609.a n : ℤ) = A014903 (n + 1)

theorem P8279200092401391609.correct : P8279200092401391609.Spec := by
  intro n
  simp only [A014903, Nat.add_sub_cancel]

end A014903

/-! ## A014903.P13160865724639745676

`(19^(n+2)-18*(n+1)-19)/324`
-/

namespace A014903.P13160865724639745676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((19 ^ (n + 2) : ℤ) - (18 * (n + 1) : ℤ) - 19 : ℚ) / 324

end

end A014903.P13160865724639745676

namespace A014903

/-- `(19^(n+2)-18*(n+1)-19)/324` -/
def P13160865724639745676.Spec : Prop :=
  ∀ n, P13160865724639745676.a n = (A014903 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13160865724639745676.correct : P13160865724639745676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014903, Nat.add_sub_cancel, A014903.P13160865724639745676.a, A014903.P8279200092401391609.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014903, Nat.add_sub_cancel, A014903.P13160865724639745676.a, A014903.P8279200092401391609.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014903

/-! ## A014903.P5808311376033472904

`∑[∑[record[19^col(n)]]]`
-/

namespace A014903.P5808311376033472904
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19 ^ SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P5808311376033472904

namespace A014903

/-- `∑[∑[record[19^col(n)]]]` -/
def P5808311376033472904.Spec : Prop :=
  ∀ n, (P5808311376033472904.a n : ℤ) = A014903 (n + 1)

end A014903

/-! ## A014903.P16332708109434410235

`∑[ogf(1/(1-20x+19x^2))]`
-/

namespace A014903.P16332708109434410235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -20, 19] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P16332708109434410235

namespace A014903

/-- `∑[ogf(1/(1-20x+19x^2))]` -/
def P16332708109434410235.Spec : Prop :=
  ∀ n, P16332708109434410235.a n = A014903 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16332708109434410235.correct : P16332708109434410235.Spec := by
  sequence_tactic Tactics.keepers_merged [A014903] [A014903.P16332708109434410235.f1, A014903.P16332708109434410235.a, A014903.P8279200092401391609.a] []

end A014903

/-! ## A014903.P4804183241185411653

`∑[∑[19*a(n-1)]]` with `a(0)=1`
-/

namespace A014903.P4804183241185411653
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  19 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P4804183241185411653

namespace A014903

/-- `∑[∑[19*a(n-1)]]` -/
def P4804183241185411653.Spec : Prop :=
  ∀ n, (P4804183241185411653.a n : ℤ) = A014903 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4804183241185411653.correct : P4804183241185411653.Spec := by
  sequence_tactic Tactics.keepers_merged [A014903] [A014903.P4804183241185411653.f2, A014903.P4804183241185411653.f1, A014903.P4804183241185411653.a, A014903.P8279200092401391609.a] []

end A014903

/-! ## A014903.P13540852951761528960

`∑[∑[A001029(n)]]`
-/

namespace A014903.P13540852951761528960
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001029 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P13540852951761528960

namespace A014903

/-- `∑[∑[A001029(n)]]` -/
def P13540852951761528960.Spec : Prop :=
  ∀ n, P13540852951761528960.a n = A014903 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13540852951761528960.correct : P13540852951761528960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014903] [A014903.P13540852951761528960.f2, A014903.P13540852951761528960.f1, A014903.P13540852951761528960.a, A014903.P8279200092401391609.a] [A001029, A001029.P392232542921323933.a]

end A014903

/-! ## A014903.P5351618993599517535

`∑[A218722(n+1)]`
-/

namespace A014903.P5351618993599517535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218722 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P5351618993599517535

namespace A014903

/-- `∑[A218722(n+1)]` -/
def P5351618993599517535.Spec : Prop :=
  ∀ n, P5351618993599517535.a n = A014903 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5351618993599517535.correct : P5351618993599517535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014903] [A014903.P5351618993599517535.f1, A014903.P5351618993599517535.a, A014903.P8279200092401391609.a] [A218722, A218722.P10082191361379387987.a]

end A014903

/-! ## A014903.P17047636151879563293

`∑[∑[A017961(2*n)]]`
-/

namespace A014903.P17047636151879563293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017961 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P17047636151879563293

namespace A014903

/-- `∑[∑[A017961(2*n)]]` -/
def P17047636151879563293.Spec : Prop :=
  ∀ n, P17047636151879563293.a n = A014903 (n + 1)

end A014903

/-! ## A014903.P7029879728980573334

`∑[∑[A017962(2*n)]]`
-/

namespace A014903.P7029879728980573334
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017962 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014903.P7029879728980573334

namespace A014903

/-- `∑[∑[A017962(2*n)]]` -/
def P7029879728980573334.Spec : Prop :=
  ∀ n, P7029879728980573334.a n = A014903 (n + 1)

end A014903

/-!
# A014904: a(1)=1, a(n) = 20*a(n-1) + n.

The programs for A014904, the canonical program `A014904.P6018701975616273623` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014904 has offset 1).

The definition of A014904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `20*a(n-1)+n+1` (program `A014904.P6018701975616273623`, by `A014904.P6018701975616273623.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014904.P2522369228654035182

`ogf(1/(1-22x+41x^2-20x^3))`
-/

namespace A014904.P2522369228654035182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -22, 41, -20] n

end

end A014904.P2522369228654035182

namespace A014904

/-- `ogf(1/(1-22x+41x^2-20x^3))` -/
def P2522369228654035182.Spec : Prop :=
  ∀ n, P2522369228654035182.a n = A014904 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2522369228654035182.correct : P2522369228654035182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014904, Nat.add_sub_cancel, A014904.P2522369228654035182.a, A014904.P6018701975616273623.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014904

/-! ## A014904.P6018701975616273623

`20*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014904

/-- `20*a(n-1)+n+1` -/
def P6018701975616273623.Spec : Prop :=
  ∀ n, (P6018701975616273623.a n : ℤ) = A014904 (n + 1)

theorem P6018701975616273623.correct : P6018701975616273623.Spec := by
  intro n
  simp only [A014904, Nat.add_sub_cancel]

end A014904

/-! ## A014904.P4014905788590566208

`(20^(n+2)-19*(n+1)-20)/361`
-/

namespace A014904.P4014905788590566208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((20 ^ (n + 2) : ℤ) - (19 * (n + 1) : ℤ) - 20 : ℚ) / 361

end

end A014904.P4014905788590566208

namespace A014904

/-- `(20^(n+2)-19*(n+1)-20)/361` -/
def P4014905788590566208.Spec : Prop :=
  ∀ n, P4014905788590566208.a n = (A014904 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4014905788590566208.correct : P4014905788590566208.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014904, Nat.add_sub_cancel, A014904.P4014905788590566208.a, A014904.P6018701975616273623.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014904, Nat.add_sub_cancel, A014904.P4014905788590566208.a, A014904.P6018701975616273623.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014904

/-! ## A014904.P854742488952487486

`∑[ogf(1/(1-21x+20x^2))]`
-/

namespace A014904.P854742488952487486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -21, 20] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014904.P854742488952487486

namespace A014904

/-- `∑[ogf(1/(1-21x+20x^2))]` -/
def P854742488952487486.Spec : Prop :=
  ∀ n, P854742488952487486.a n = A014904 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P854742488952487486.correct : P854742488952487486.Spec := by
  sequence_tactic Tactics.keepers_merged [A014904] [A014904.P854742488952487486.f1, A014904.P854742488952487486.a, A014904.P6018701975616273623.a] []

end A014904

/-! ## A014904.P2663982304172850910

`∑[∑[20*a(n-1)]]` with `a(0)=1`
-/

namespace A014904.P2663982304172850910
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  20 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014904.P2663982304172850910

namespace A014904

/-- `∑[∑[20*a(n-1)]]` -/
def P2663982304172850910.Spec : Prop :=
  ∀ n, (P2663982304172850910.a n : ℤ) = A014904 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2663982304172850910.correct : P2663982304172850910.Spec := by
  sequence_tactic Tactics.keepers_merged [A014904] [A014904.P2663982304172850910.f2, A014904.P2663982304172850910.f1, A014904.P2663982304172850910.a, A014904.P6018701975616273623.a] []

end A014904

/-! ## A014904.P15016855219493184319

`2*10*a(n-1)-xor(n, -1)` with `a(0)=1`
-/

namespace A014904.P15016855219493184319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (10 * a (n - 1)) - Int.xor (n : ℤ) (-1)

end

end A014904.P15016855219493184319

namespace A014904

/-- `2*10*a(n-1)-xor(n, -1)` -/
def P15016855219493184319.Spec : Prop :=
  ∀ n, P15016855219493184319.a n = A014904 (n + 1)

end A014904

/-! ## A014904.P1897070232713245147

`∑[∑[A009964(n)]]`
-/

namespace A014904.P1897070232713245147
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009964 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014904.P1897070232713245147

namespace A014904

/-- `∑[∑[A009964(n)]]` -/
def P1897070232713245147.Spec : Prop :=
  ∀ n, P1897070232713245147.a n = A014904 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1897070232713245147.correct : P1897070232713245147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014904] [A014904.P1897070232713245147.f2, A014904.P1897070232713245147.f1, A014904.P1897070232713245147.a, A014904.P6018701975616273623.a] [A009964, A009964.P4172866360070751422.a]

end A014904

/-! ## A014904.P12373311202202021505

`∑[A064108(n+1)]`
-/

namespace A014904.P12373311202202021505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064108 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014904.P12373311202202021505

namespace A014904

/-- `∑[A064108(n+1)]` -/
def P12373311202202021505.Spec : Prop :=
  ∀ n, P12373311202202021505.a n = A014904 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12373311202202021505.correct : P12373311202202021505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014904] [A014904.P12373311202202021505.f1, A014904.P12373311202202021505.a, A014904.P6018701975616273623.a] [A064108, A064108.P1250208547377425864.a]

end A014904

/-! ## A014904.P13832458438667651920

`∑[∑[A017964(2*n)]]`
-/

namespace A014904.P13832458438667651920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017964 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014904.P13832458438667651920

namespace A014904

/-- `∑[∑[A017964(2*n)]]` -/
def P13832458438667651920.Spec : Prop :=
  ∀ n, P13832458438667651920.a n = A014904 (n + 1)

end A014904

/-! ## A014904.P11176208696249371020

`∑[∑[A017965(2*n)]]`
-/

namespace A014904.P11176208696249371020
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017965 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014904.P11176208696249371020

namespace A014904

/-- `∑[∑[A017965(2*n)]]` -/
def P11176208696249371020.Spec : Prop :=
  ∀ n, P11176208696249371020.a n = A014904 (n + 1)

end A014904

/-!
# A014905: a(1)=1, a(n) = 21*a(n-1) + n.

The programs for A014905, the canonical program `A014905.P10861843166455046838` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014905 has offset 1).

The definition of A014905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `21*a(n-1)+n+1` (program `A014905.P10861843166455046838`, by `A014905.P10861843166455046838.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014905.P7429989394244014733

`ogf(1/(1-23x+43x^2-21x^3))`
-/

namespace A014905.P7429989394244014733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -23, 43, -21] n

end

end A014905.P7429989394244014733

namespace A014905

/-- `ogf(1/(1-23x+43x^2-21x^3))` -/
def P7429989394244014733.Spec : Prop :=
  ∀ n, P7429989394244014733.a n = A014905 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7429989394244014733.correct : P7429989394244014733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014905, Nat.add_sub_cancel, A014905.P7429989394244014733.a, A014905.P10861843166455046838.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014905

/-! ## A014905.P10861843166455046838

`21*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014905

/-- `21*a(n-1)+n+1` -/
def P10861843166455046838.Spec : Prop :=
  ∀ n, (P10861843166455046838.a n : ℤ) = A014905 (n + 1)

theorem P10861843166455046838.correct : P10861843166455046838.Spec := by
  intro n
  simp only [A014905, Nat.add_sub_cancel]

end A014905

/-! ## A014905.P14957251624007957420

`(21^(n+2)-20*(n+1)-21)/400`
-/

namespace A014905.P14957251624007957420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((21 ^ (n + 2) : ℤ) - (20 * (n + 1) : ℤ) - 21 : ℚ) / 400

end

end A014905.P14957251624007957420

namespace A014905

/-- `(21^(n+2)-20*(n+1)-21)/400` -/
def P14957251624007957420.Spec : Prop :=
  ∀ n, P14957251624007957420.a n = (A014905 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14957251624007957420.correct : P14957251624007957420.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014905, Nat.add_sub_cancel, A014905.P14957251624007957420.a, A014905.P10861843166455046838.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014905, Nat.add_sub_cancel, A014905.P14957251624007957420.a, A014905.P10861843166455046838.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014905

/-! ## A014905.P3922918529889809549

`∑[∑[or(1, 21^n)]]`
-/

namespace A014905.P3922918529889809549
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (21 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P3922918529889809549

namespace A014905

/-- `∑[∑[or(1, 21^n)]]` -/
def P3922918529889809549.Spec : Prop :=
  ∀ n, (P3922918529889809549.a n : ℤ) = A014905 (n + 1)

end A014905

/-! ## A014905.P1923278795327075216

`∑[ogf(1/(1-22x+21x^2))]`
-/

namespace A014905.P1923278795327075216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -22, 21] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P1923278795327075216

namespace A014905

/-- `∑[ogf(1/(1-22x+21x^2))]` -/
def P1923278795327075216.Spec : Prop :=
  ∀ n, P1923278795327075216.a n = A014905 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1923278795327075216.correct : P1923278795327075216.Spec := by
  sequence_tactic Tactics.keepers_merged [A014905] [A014905.P1923278795327075216.f1, A014905.P1923278795327075216.a, A014905.P10861843166455046838.a] []

end A014905

/-! ## A014905.P10430657712387917538

`∑[∑[21*a(n-1)]]` with `a(0)=1`
-/

namespace A014905.P10430657712387917538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  21 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P10430657712387917538

namespace A014905

/-- `∑[∑[21*a(n-1)]]` -/
def P10430657712387917538.Spec : Prop :=
  ∀ n, (P10430657712387917538.a n : ℤ) = A014905 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10430657712387917538.correct : P10430657712387917538.Spec := by
  sequence_tactic Tactics.keepers_merged [A014905] [A014905.P10430657712387917538.f2, A014905.P10430657712387917538.f1, A014905.P10430657712387917538.a, A014905.P10861843166455046838.a] []

end A014905

/-! ## A014905.P681807458302311848

`∑[∑[fp[∑[cot(n+1)]]^n]]`
-/

namespace A014905.P681807458302311848
noncomputable section

def f4 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (n + 1 : ℝ)

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f3 j) 0 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P681807458302311848

namespace A014905

/-- `∑[∑[fp[∑[cot(n+1)]]^n]]` -/
def P681807458302311848.Spec : Prop :=
  ∀ n, (P681807458302311848.a n : ℤ) = A014905 (n + 1)

end A014905

/-! ## A014905.P9086432448177124394

`∑[∑[A009965(n)]]`
-/

namespace A014905.P9086432448177124394
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009965 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P9086432448177124394

namespace A014905

/-- `∑[∑[A009965(n)]]` -/
def P9086432448177124394.Spec : Prop :=
  ∀ n, P9086432448177124394.a n = A014905 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9086432448177124394.correct : P9086432448177124394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014905] [A014905.P9086432448177124394.f2, A014905.P9086432448177124394.f1, A014905.P9086432448177124394.a, A014905.P10861843166455046838.a] [A009965, A009965.P13848697580637964592.a]

end A014905

/-! ## A014905.P14574825249557755589

`∑[A218724(n+1)]`
-/

namespace A014905.P14574825249557755589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218724 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P14574825249557755589

namespace A014905

/-- `∑[A218724(n+1)]` -/
def P14574825249557755589.Spec : Prop :=
  ∀ n, P14574825249557755589.a n = A014905 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14574825249557755589.correct : P14574825249557755589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014905] [A014905.P14574825249557755589.f1, A014905.P14574825249557755589.a, A014905.P10861843166455046838.a] [A218724, A218724.P3116493685396923150.a]

end A014905

/-! ## A014905.P14924859147944690143

`∑[∑[A017967(2*n)]]`
-/

namespace A014905.P14924859147944690143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017967 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014905.P14924859147944690143

namespace A014905

/-- `∑[∑[A017967(2*n)]]` -/
def P14924859147944690143.Spec : Prop :=
  ∀ n, P14924859147944690143.a n = A014905 (n + 1)

end A014905

/-!
# A014906: Inverse of 897th cyclotomic polynomial.

The programs for A014906, there is no canonical definition to state claims against.
-/

/-! ## A014906.P16283601839707297733

`A015803(n)*A033999(n)`
-/

namespace A014906.P16283601839707297733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015803 n * A033999 n

end

end A014906.P16283601839707297733

/-! ## A014906.P1925172135439773174

`A016395(A073785(n))`
-/

namespace A014906.P1925172135439773174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016395 (A073785 n).toNat

end

end A014906.P1925172135439773174

/-! ## A014906.P2900050464870686029

`A011646(A281899(n))`
-/

namespace A014906.P2900050464870686029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 (A281899 n).toNat

end

end A014906.P2900050464870686029

/-!
# A014907: a(1)=1, a(n) = 22*a(n-1) + n.

The programs for A014907, the canonical program `A014907.P8828757559003531479` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014907 has offset 1).

The definition of A014907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `22*a(n-1)+n+1` (program `A014907.P8828757559003531479`, by `A014907.P8828757559003531479.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014907.P17334859515712361021

`ogf(1/(1-24x+45x^2-22x^3))`
-/

namespace A014907.P17334859515712361021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -24, 45, -22] n

end

end A014907.P17334859515712361021

namespace A014907

/-- `ogf(1/(1-24x+45x^2-22x^3))` -/
def P17334859515712361021.Spec : Prop :=
  ∀ n, P17334859515712361021.a n = A014907 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17334859515712361021.correct : P17334859515712361021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014907, Nat.add_sub_cancel, A014907.P17334859515712361021.a, A014907.P8828757559003531479.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014907

/-! ## A014907.P8828757559003531479

`22*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014907

/-- `22*a(n-1)+n+1` -/
def P8828757559003531479.Spec : Prop :=
  ∀ n, (P8828757559003531479.a n : ℤ) = A014907 (n + 1)

theorem P8828757559003531479.correct : P8828757559003531479.Spec := by
  intro n
  simp only [A014907, Nat.add_sub_cancel]

end A014907

/-! ## A014907.P15868836751586630212

`(22^(n+2)-21*(n+1)-22)/441`
-/

namespace A014907.P15868836751586630212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((22 ^ (n + 2) : ℤ) - (21 * (n + 1) : ℤ) - 22 : ℚ) / 441

end

end A014907.P15868836751586630212

namespace A014907

/-- `(22^(n+2)-21*(n+1)-22)/441` -/
def P15868836751586630212.Spec : Prop :=
  ∀ n, P15868836751586630212.a n = (A014907 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15868836751586630212.correct : P15868836751586630212.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014907, Nat.add_sub_cancel, A014907.P15868836751586630212.a, A014907.P8828757559003531479.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014907, Nat.add_sub_cancel, A014907.P15868836751586630212.a, A014907.P8828757559003531479.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014907

/-! ## A014907.P1853128695202960741

`∑[ogf(1/(1-23x+22x^2))]`
-/

namespace A014907.P1853128695202960741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -23, 22] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P1853128695202960741

namespace A014907

/-- `∑[ogf(1/(1-23x+22x^2))]` -/
def P1853128695202960741.Spec : Prop :=
  ∀ n, P1853128695202960741.a n = A014907 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1853128695202960741.correct : P1853128695202960741.Spec := by
  sequence_tactic Tactics.keepers_merged [A014907] [A014907.P1853128695202960741.f1, A014907.P1853128695202960741.a, A014907.P8828757559003531479.a] []

end A014907

/-! ## A014907.P8658549501063341709

`∑[∑[22*a(n-1)]]` with `a(0)=1`
-/

namespace A014907.P8658549501063341709
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  22 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P8658549501063341709

namespace A014907

/-- `∑[∑[22*a(n-1)]]` -/
def P8658549501063341709.Spec : Prop :=
  ∀ n, (P8658549501063341709.a n : ℤ) = A014907 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8658549501063341709.correct : P8658549501063341709.Spec := by
  sequence_tactic Tactics.keepers_merged [A014907] [A014907.P8658549501063341709.f2, A014907.P8658549501063341709.f1, A014907.P8658549501063341709.a, A014907.P8828757559003531479.a] []

end A014907

/-! ## A014907.P16328291634007027801

`∑[∑[A009966(n)]]`
-/

namespace A014907.P16328291634007027801
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009966 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P16328291634007027801

namespace A014907

/-- `∑[∑[A009966(n)]]` -/
def P16328291634007027801.Spec : Prop :=
  ∀ n, P16328291634007027801.a n = A014907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16328291634007027801.correct : P16328291634007027801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014907] [A014907.P16328291634007027801.f2, A014907.P16328291634007027801.f1, A014907.P16328291634007027801.a, A014907.P8828757559003531479.a] [A009966, A009966.P9226435468646209523.a]

end A014907

/-! ## A014907.P16936484617365923576

`∑[A218725(n+1)]`
-/

namespace A014907.P16936484617365923576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218725 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P16936484617365923576

namespace A014907

/-- `∑[A218725(n+1)]` -/
def P16936484617365923576.Spec : Prop :=
  ∀ n, P16936484617365923576.a n = A014907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16936484617365923576.correct : P16936484617365923576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014907] [A014907.P16936484617365923576.f1, A014907.P16936484617365923576.a, A014907.P8828757559003531479.a] [A218725, A218725.P5376290345054570450.a]

end A014907

/-! ## A014907.P11383684133482568553

`∑[∑[A017970(2*n)]]`
-/

namespace A014907.P11383684133482568553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017970 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P11383684133482568553

namespace A014907

/-- `∑[∑[A017970(2*n)]]` -/
def P11383684133482568553.Spec : Prop :=
  ∀ n, P11383684133482568553.a n = A014907 (n + 1)

end A014907

/-! ## A014907.P7630247500951957092

`∑[∑[A017971(2*n)]]`
-/

namespace A014907.P7630247500951957092
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017971 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P7630247500951957092

namespace A014907

/-- `∑[∑[A017971(2*n)]]` -/
def P7630247500951957092.Spec : Prop :=
  ∀ n, P7630247500951957092.a n = A014907 (n + 1)

end A014907

/-! ## A014907.P10363092480666374391

`∑[∑[A017972(2*n)]]`
-/

namespace A014907.P10363092480666374391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017972 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014907.P10363092480666374391

namespace A014907

/-- `∑[∑[A017972(2*n)]]` -/
def P10363092480666374391.Spec : Prop :=
  ∀ n, P10363092480666374391.a n = A014907 (n + 1)

end A014907

/-!
# A014908: Inverse of 899th cyclotomic polynomial.

The programs for A014908, there is no canonical definition to state claims against.
-/

/-! ## A014908.P14965313675418485032

`A015807(n)*A033999(n)`
-/

namespace A014908.P14965313675418485032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015807 n * A033999 n

end

end A014908.P14965313675418485032

/-! ## A014908.P15887306638588750792

`A016030(A225859(n+2))`
-/

namespace A014908.P15887306638588750792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016030 (A225859 (n + 2)).toNat

end

end A014908.P15887306638588750792

/-! ## A014908.P461007968634660026

`A015772(A028776(n+1))`
-/

namespace A014908.P461007968634660026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015772 (A028776 (n + 1)).toNat

end

end A014908.P461007968634660026

/-! ## A014908.P13232011322869124696

`A015526(A051882(n+2))`
-/

namespace A014908.P13232011322869124696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015526 (A051882 (n + 2)).toNat

end

end A014908.P13232011322869124696

/-! ## A014908.P11592085350354120378

`A015936(A322547(n+2))`
-/

namespace A014908.P11592085350354120378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015936 (A322547 (n + 2)).toNat

end

end A014908.P11592085350354120378

/-!
# A014909: a(1)=1, a(n) = 23*a(n-1) + n.

The programs for A014909, the canonical program `A014909.P5160931632845090089` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014909 has offset 1).

The definition of A014909 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `23*a(n-1)+n+1` (program `A014909.P5160931632845090089`, by `A014909.P5160931632845090089.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014909.P7194738807557872711

`ogf(1/(1-25x+47x^2-23x^3))`
-/

namespace A014909.P7194738807557872711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -25, 47, -23] n

end

end A014909.P7194738807557872711

namespace A014909

/-- `ogf(1/(1-25x+47x^2-23x^3))` -/
def P7194738807557872711.Spec : Prop :=
  ∀ n, P7194738807557872711.a n = A014909 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7194738807557872711.correct : P7194738807557872711.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014909, Nat.add_sub_cancel, A014909.P7194738807557872711.a, A014909.P5160931632845090089.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014909

/-! ## A014909.P5160931632845090089

`23*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014909

/-- `23*a(n-1)+n+1` -/
def P5160931632845090089.Spec : Prop :=
  ∀ n, (P5160931632845090089.a n : ℤ) = A014909 (n + 1)

theorem P5160931632845090089.correct : P5160931632845090089.Spec := by
  intro n
  simp only [A014909, Nat.add_sub_cancel]

end A014909

/-! ## A014909.P13952087882135959782

`(23^(n+2)-22*(n+1)-23)/484`
-/

namespace A014909.P13952087882135959782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((23 ^ (n + 2) : ℤ) - (22 * (n + 1) : ℤ) - 23 : ℚ) / 484

end

end A014909.P13952087882135959782

namespace A014909

/-- `(23^(n+2)-22*(n+1)-23)/484` -/
def P13952087882135959782.Spec : Prop :=
  ∀ n, P13952087882135959782.a n = (A014909 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13952087882135959782.correct : P13952087882135959782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014909, Nat.add_sub_cancel, A014909.P13952087882135959782.a, A014909.P5160931632845090089.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014909, Nat.add_sub_cancel, A014909.P13952087882135959782.a, A014909.P5160931632845090089.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014909

/-! ## A014909.P13326143765343710780

`∑[∑[record[23*T(n-1,k-1)]]]` with `a(0)=1`
-/

namespace A014909.P13326143765343710780
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  23 * SequenceMachineLib.triUpLeft f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P13326143765343710780

namespace A014909

/-- `∑[∑[record[23*T(n-1,k-1)]]]` -/
def P13326143765343710780.Spec : Prop :=
  ∀ n, (P13326143765343710780.a n : ℤ) = A014909 (n + 1)

end A014909

/-! ## A014909.P13063823214968285209

`∑[∑[record[23^col(n)]]]`
-/

namespace A014909.P13063823214968285209
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  23 ^ SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P13063823214968285209

namespace A014909

/-- `∑[∑[record[23^col(n)]]]` -/
def P13063823214968285209.Spec : Prop :=
  ∀ n, (P13063823214968285209.a n : ℤ) = A014909 (n + 1)

end A014909

/-! ## A014909.P4663199879190590683

`∑[ogf(1/(1-24x+23x^2))]`
-/

namespace A014909.P4663199879190590683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -24, 23] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P4663199879190590683

namespace A014909

/-- `∑[ogf(1/(1-24x+23x^2))]` -/
def P4663199879190590683.Spec : Prop :=
  ∀ n, P4663199879190590683.a n = A014909 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4663199879190590683.correct : P4663199879190590683.Spec := by
  sequence_tactic Tactics.keepers_merged [A014909] [A014909.P4663199879190590683.f1, A014909.P4663199879190590683.a, A014909.P5160931632845090089.a] []

end A014909

/-! ## A014909.P13408316115542975750

`∑[∑[23*a(n-1)]]` with `a(0)=1`
-/

namespace A014909.P13408316115542975750
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  23 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P13408316115542975750

namespace A014909

/-- `∑[∑[23*a(n-1)]]` -/
def P13408316115542975750.Spec : Prop :=
  ∀ n, (P13408316115542975750.a n : ℤ) = A014909 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13408316115542975750.correct : P13408316115542975750.Spec := by
  sequence_tactic Tactics.keepers_merged [A014909] [A014909.P13408316115542975750.f2, A014909.P13408316115542975750.f1, A014909.P13408316115542975750.a, A014909.P5160931632845090089.a] []

end A014909

/-! ## A014909.P7727393137332609750

`∑[∑[A009967(n)]]`
-/

namespace A014909.P7727393137332609750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009967 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P7727393137332609750

namespace A014909

/-- `∑[∑[A009967(n)]]` -/
def P7727393137332609750.Spec : Prop :=
  ∀ n, P7727393137332609750.a n = A014909 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7727393137332609750.correct : P7727393137332609750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014909] [A014909.P7727393137332609750.f2, A014909.P7727393137332609750.f1, A014909.P7727393137332609750.a, A014909.P5160931632845090089.a] [A009967, A009967.P16923268497434393121.a]

end A014909

/-! ## A014909.P12606523392645493170

`∑[A218726(n+1)]`
-/

namespace A014909.P12606523392645493170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218726 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P12606523392645493170

namespace A014909

/-- `∑[A218726(n+1)]` -/
def P12606523392645493170.Spec : Prop :=
  ∀ n, P12606523392645493170.a n = A014909 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12606523392645493170.correct : P12606523392645493170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014909] [A014909.P12606523392645493170.f1, A014909.P12606523392645493170.a, A014909.P5160931632845090089.a] [A218726, A218726.P8694309931938279813.a]

end A014909

/-! ## A014909.P5802496446470188756

`∑[∑[A017973(2*n)]]`
-/

namespace A014909.P5802496446470188756
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017973 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014909.P5802496446470188756

namespace A014909

/-- `∑[∑[A017973(2*n)]]` -/
def P5802496446470188756.Spec : Prop :=
  ∀ n, P5802496446470188756.a n = A014909 (n + 1)

end A014909

/-!
# A014910: Inverse of 901st cyclotomic polynomial.

The programs for A014910, there is no canonical definition to state claims against.
-/

/-! ## A014910.P14732052191482987967

`A015811(n)*A165326(n+1)`
-/

namespace A014910.P14732052191482987967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015811 n * A165326 (n + 1)

end

end A014910.P14732052191482987967

/-! ## A014910.P6561657680844948559

`1-floor(A196026(n+1)/21)`
-/

namespace A014910.P6561657680844948559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊(A196026 (n + 1) : ℚ) / 21⌋

end

end A014910.P6561657680844948559

/-! ## A014910.P13075482345788481360

`A015918(A356841(n+1)+2)`
-/

namespace A014910.P13075482345788481360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015918 (A356841 (n + 1) + 2).toNat

end

end A014910.P13075482345788481360

/-! ## A014910.P1695566606241404696

`A016068(A347457(n+1)+10)`
-/

namespace A014910.P1695566606241404696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016068 (A347457 (n + 1) + 10).toNat

end

end A014910.P1695566606241404696

/-! ## A014910.P12380275728596524159

`A016272(lt[A006753(n+4), A297749(2*(n+2))])`
-/

namespace A014910.P12380275728596524159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006753 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297749 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014910.P12380275728596524159

/-! ## A014910.P10479617962796982497

`A015952(comp[A198778(n+1)]+12)`
-/

namespace A014910.P10479617962796982497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198778 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015952 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 12)

end

end A014910.P10479617962796982497

/-! ## A014910.P14340417126040239704

`3-A004218(A213309(2*(n+2)))`
-/

namespace A014910.P14340417126040239704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A004218 (A213309 (2 * (n + 2))).toNat

end

end A014910.P14340417126040239704

/-! ## A014910.P4996442622534757418

`3-A055642(A213309(2*n+4))`
-/

namespace A014910.P4996442622534757418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A055642 (A213309 (2 * n + 4)).toNat

end

end A014910.P4996442622534757418

/-!
# A014911: Inverse of 902nd cyclotomic polynomial.

The programs for A014911, there is no canonical definition to state claims against.
-/

/-! ## A014911.P11537170822923715555

`A014460(n)*A033999(n)`
-/

namespace A014911.P11537170822923715555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014460 n * A033999 n

end

end A014911.P11537170822923715555

/-! ## A014911.P9553584382277221684

`A015813(2*n)`
-/

namespace A014911.P9553584382277221684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015813 (2 * n)

end

end A014911.P9553584382277221684

/-! ## A014911.P7606543688653144706

`A015127(A328617(n+2))`
-/

namespace A014911.P7606543688653144706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015127 (A328617 (n + 2)).toNat

end

end A014911.P7606543688653144706

/-! ## A014911.P4205419073138266704

`A015483(A004896(n+1))`
-/

namespace A014911.P4205419073138266704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015483 (A004896 (n + 1)).toNat

end

end A014911.P4205419073138266704

/-!
# A014912: Inverse of 903rd cyclotomic polynomial.

The programs for A014912, there is no canonical definition to state claims against.
-/

/-! ## A014912.P324375333609214225

`A015815(n)*A033999(n)`
-/

namespace A014912.P324375333609214225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015815 n * A033999 n

end

end A014912.P324375333609214225

/-! ## A014912.P13191827154775177799

`A014996(A175427(n+1))`
-/

namespace A014912.P13191827154775177799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014996 (A175427 (n + 1)).toNat

end

end A014912.P13191827154775177799

/-! ## A014912.P16748814962433642110

`A014660(A048338(n))`
-/

namespace A014912.P16748814962433642110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014660 (A048338 n).toNat

end

end A014912.P16748814962433642110

/-!
# A014913: a(1)=1, a(n) = 24*a(n-1) + n.

The programs for A014913, the canonical program `A014913.P11856912037929120828` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014913 has offset 1).

The definition of A014913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `24*a(n-1)+n+1` (program `A014913.P11856912037929120828`, by `A014913.P11856912037929120828.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014913.P13019225925048552383

`ogf(1/(1-26x+49x^2-24x^3))`
-/

namespace A014913.P13019225925048552383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -26, 49, -24] n

end

end A014913.P13019225925048552383

namespace A014913

/-- `ogf(1/(1-26x+49x^2-24x^3))` -/
def P13019225925048552383.Spec : Prop :=
  ∀ n, P13019225925048552383.a n = A014913 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13019225925048552383.correct : P13019225925048552383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014913, Nat.add_sub_cancel, A014913.P13019225925048552383.a, A014913.P11856912037929120828.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014913

/-! ## A014913.P11856912037929120828

`24*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014913

/-- `24*a(n-1)+n+1` -/
def P11856912037929120828.Spec : Prop :=
  ∀ n, (P11856912037929120828.a n : ℤ) = A014913 (n + 1)

theorem P11856912037929120828.correct : P11856912037929120828.Spec := by
  intro n
  simp only [A014913, Nat.add_sub_cancel]

end A014913

/-! ## A014913.P17817865518927785173

`(24^(n+2)-23*(n+1)-24)/529`
-/

namespace A014913.P17817865518927785173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((24 ^ (n + 2) : ℤ) - (23 * (n + 1) : ℤ) - 24 : ℚ) / 529

end

end A014913.P17817865518927785173

namespace A014913

/-- `(24^(n+2)-23*(n+1)-24)/529` -/
def P17817865518927785173.Spec : Prop :=
  ∀ n, P17817865518927785173.a n = (A014913 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17817865518927785173.correct : P17817865518927785173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014913, Nat.add_sub_cancel, A014913.P17817865518927785173.a, A014913.P11856912037929120828.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014913, Nat.add_sub_cancel, A014913.P17817865518927785173.a, A014913.P11856912037929120828.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014913

/-! ## A014913.P8762685788775840216

`∑[or(1, ∑[24^n])]`
-/

namespace A014913.P8762685788775840216
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P8762685788775840216

namespace A014913

/-- `∑[or(1, ∑[24^n])]` -/
def P8762685788775840216.Spec : Prop :=
  ∀ n, (P8762685788775840216.a n : ℤ) = A014913 (n + 1)

end A014913

/-! ## A014913.P1128581917853214360

`∑[ogf(1/(1-25x+24x^2))]`
-/

namespace A014913.P1128581917853214360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -25, 24] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P1128581917853214360

namespace A014913

/-- `∑[ogf(1/(1-25x+24x^2))]` -/
def P1128581917853214360.Spec : Prop :=
  ∀ n, P1128581917853214360.a n = A014913 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1128581917853214360.correct : P1128581917853214360.Spec := by
  sequence_tactic Tactics.keepers_merged [A014913] [A014913.P1128581917853214360.f1, A014913.P1128581917853214360.a, A014913.P11856912037929120828.a] []

end A014913

/-! ## A014913.P15709690654057914311

`∑[∑[24*a(n-1)]]` with `a(0)=1`
-/

namespace A014913.P15709690654057914311
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  24 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P15709690654057914311

namespace A014913

/-- `∑[∑[24*a(n-1)]]` -/
def P15709690654057914311.Spec : Prop :=
  ∀ n, (P15709690654057914311.a n : ℤ) = A014913 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15709690654057914311.correct : P15709690654057914311.Spec := by
  sequence_tactic Tactics.keepers_merged [A014913] [A014913.P15709690654057914311.f2, A014913.P15709690654057914311.f1, A014913.P15709690654057914311.a, A014913.P11856912037929120828.a] []

end A014913

/-! ## A014913.P5206318310533426739

`∑[∑[A009968(n)]]`
-/

namespace A014913.P5206318310533426739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009968 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P5206318310533426739

namespace A014913

/-- `∑[∑[A009968(n)]]` -/
def P5206318310533426739.Spec : Prop :=
  ∀ n, P5206318310533426739.a n = A014913 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5206318310533426739.correct : P5206318310533426739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014913] [A014913.P5206318310533426739.f2, A014913.P5206318310533426739.f1, A014913.P5206318310533426739.a, A014913.P11856912037929120828.a] [A009968, A009968.P13303915653291488908.a]

end A014913

/-! ## A014913.P10458853676559219480

`∑[A218727(n+1)]`
-/

namespace A014913.P10458853676559219480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P10458853676559219480

namespace A014913

/-- `∑[A218727(n+1)]` -/
def P10458853676559219480.Spec : Prop :=
  ∀ n, P10458853676559219480.a n = A014913 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10458853676559219480.correct : P10458853676559219480.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014913] [A014913.P10458853676559219480.f1, A014913.P10458853676559219480.a, A014913.P11856912037929120828.a] [A218727, A218727.P17715519711891739675.a]

end A014913

/-! ## A014913.P6485254069473122671

`∑[∑[A017976(2*n)]]`
-/

namespace A014913.P6485254069473122671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017976 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P6485254069473122671

namespace A014913

/-- `∑[∑[A017976(2*n)]]` -/
def P6485254069473122671.Spec : Prop :=
  ∀ n, P6485254069473122671.a n = A014913 (n + 1)

end A014913

/-! ## A014913.P2320655039572154031

`∑[∑[A017977(2*n)]]`
-/

namespace A014913.P2320655039572154031
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017977 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014913.P2320655039572154031

namespace A014913

/-- `∑[∑[A017977(2*n)]]` -/
def P2320655039572154031.Spec : Prop :=
  ∀ n, P2320655039572154031.a n = A014913 (n + 1)

end A014913

/-!
# A014914: a(1)=1, a(n) = 25*a(n-1) + n.

The programs for A014914, the canonical program `A014914.P14360103785162854271` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014914 has offset 1).

The definition of A014914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `25*a(n-1)+n+1` (program `A014914.P14360103785162854271`, by `A014914.P14360103785162854271.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014914.P9344606408648649251

`ogf(1/(1-27x+51x^2-25x^3))`
-/

namespace A014914.P9344606408648649251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -27, 51, -25] n

end

end A014914.P9344606408648649251

namespace A014914

/-- `ogf(1/(1-27x+51x^2-25x^3))` -/
def P9344606408648649251.Spec : Prop :=
  ∀ n, P9344606408648649251.a n = A014914 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9344606408648649251.correct : P9344606408648649251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014914, Nat.add_sub_cancel, A014914.P9344606408648649251.a, A014914.P14360103785162854271.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014914

/-! ## A014914.P14360103785162854271

`25*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014914

/-- `25*a(n-1)+n+1` -/
def P14360103785162854271.Spec : Prop :=
  ∀ n, (P14360103785162854271.a n : ℤ) = A014914 (n + 1)

theorem P14360103785162854271.correct : P14360103785162854271.Spec := by
  intro n
  simp only [A014914, Nat.add_sub_cancel]

end A014914

/-! ## A014914.P4008561801317424368

`(25^(n+2)-24*(n+1)-25)/576`
-/

namespace A014914.P4008561801317424368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((25 ^ (n + 2) : ℤ) - (24 * (n + 1) : ℤ) - 25 : ℚ) / 576

end

end A014914.P4008561801317424368

namespace A014914

/-- `(25^(n+2)-24*(n+1)-25)/576` -/
def P4008561801317424368.Spec : Prop :=
  ∀ n, P4008561801317424368.a n = (A014914 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4008561801317424368.correct : P4008561801317424368.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014914, Nat.add_sub_cancel, A014914.P4008561801317424368.a, A014914.P14360103785162854271.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014914, Nat.add_sub_cancel, A014914.P4008561801317424368.a, A014914.P14360103785162854271.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014914

/-! ## A014914.P14545968311210577368

`∑[∑[record[(-5)^n]]]`
-/

namespace A014914.P14545968311210577368
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-5) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014914.P14545968311210577368

namespace A014914

/-- `∑[∑[record[(-5)^n]]]` -/
def P14545968311210577368.Spec : Prop :=
  ∀ n, P14545968311210577368.a n = A014914 (n + 1)

end A014914

/-! ## A014914.P14679213897958703427

`∑[∑[ogf(1/(1-25x))]]`
-/

namespace A014914.P14679213897958703427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -25] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014914.P14679213897958703427

namespace A014914

/-- `∑[∑[ogf(1/(1-25x))]]` -/
def P14679213897958703427.Spec : Prop :=
  ∀ n, P14679213897958703427.a n = A014914 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14679213897958703427.correct : P14679213897958703427.Spec := by
  sequence_tactic Tactics.keepers_merged [A014914] [A014914.P14679213897958703427.f2, A014914.P14679213897958703427.f1, A014914.P14679213897958703427.a, A014914.P14360103785162854271.a] []

end A014914

/-! ## A014914.P16805378559429613659

`∑[∑[25*a(n-1)]]` with `a(0)=1`
-/

namespace A014914.P16805378559429613659
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  25 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014914.P16805378559429613659

namespace A014914

/-- `∑[∑[25*a(n-1)]]` -/
def P16805378559429613659.Spec : Prop :=
  ∀ n, (P16805378559429613659.a n : ℤ) = A014914 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16805378559429613659.correct : P16805378559429613659.Spec := by
  sequence_tactic Tactics.keepers_merged [A014914] [A014914.P16805378559429613659.f2, A014914.P16805378559429613659.f1, A014914.P16805378559429613659.a, A014914.P14360103785162854271.a] []

end A014914

/-! ## A014914.P6580696553280274618

`25*a(n-1)+1+n` with `a(0)=1`
-/

namespace A014914.P6580696553280274618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  25 * a (n - 1) + 1 + n

end

end A014914.P6580696553280274618

namespace A014914

/-- `25*a(n-1)+1+n` -/
def P6580696553280274618.Spec : Prop :=
  ∀ n, (P6580696553280274618.a n : ℤ) = A014914 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6580696553280274618.correct : P6580696553280274618.Spec := by
  intro n
  simp only [A014914, Nat.add_sub_cancel, A014914.P6580696553280274618.a, A014914.P14360103785162854271.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A014914

/-! ## A014914.P1184678612943083865

`a(n-1)/(1/5)²+n+1` with `a(0)=1`
-/

namespace A014914.P1184678612943083865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 5) ^ 2 + (n + 1 : ℚ)

end

end A014914.P1184678612943083865

namespace A014914

/-- `a(n-1)/(1/5)²+n+1` -/
def P1184678612943083865.Spec : Prop :=
  ∀ n, P1184678612943083865.a n = (A014914 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P1184678612943083865.correct : P1184678612943083865.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014914] [A014914.P1184678612943083865.a, A014914.P14360103785162854271.a] []

end A014914

/-! ## A014914.P12140669713271753456

`∑[∑[A009969(n)]]`
-/

namespace A014914.P12140669713271753456
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009969 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014914.P12140669713271753456

namespace A014914

/-- `∑[∑[A009969(n)]]` -/
def P12140669713271753456.Spec : Prop :=
  ∀ n, P12140669713271753456.a n = A014914 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12140669713271753456.correct : P12140669713271753456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014914] [A014914.P12140669713271753456.f2, A014914.P12140669713271753456.f1, A014914.P12140669713271753456.a, A014914.P14360103785162854271.a] [A009969, A009969.P12267461118234656815.a]

end A014914

/-! ## A014914.P8477426306302703869

`∑[A218728(n+1)]`
-/

namespace A014914.P8477426306302703869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014914.P8477426306302703869

namespace A014914

/-- `∑[A218728(n+1)]` -/
def P8477426306302703869.Spec : Prop :=
  ∀ n, P8477426306302703869.a n = A014914 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8477426306302703869.correct : P8477426306302703869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014914] [A014914.P8477426306302703869.f1, A014914.P8477426306302703869.a, A014914.P14360103785162854271.a] [A218728, A218728.P2569341767872769614.a]

end A014914

/-!
# A014915: a(1)=1, a(n) = n*3^(n-1) + a(n-1).

The programs for A014915, the canonical program `A014915.P17050348260165996273` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014915 has offset 1).

The definition of A014915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*3^n+a(n-1)` (program `A014915.P17050348260165996273`, by `A014915.P17050348260165996273.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014915.P14823196996531568361

`ogf(1/(1-7x+15x^2-9x^3))`
-/

namespace A014915.P14823196996531568361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -7, 15, -9] n

end

end A014915.P14823196996531568361

namespace A014915

/-- `ogf(1/(1-7x+15x^2-9x^3))` -/
def P14823196996531568361.Spec : Prop :=
  ∀ n, P14823196996531568361.a n = A014915 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14823196996531568361.correct : P14823196996531568361.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014915, Nat.add_sub_cancel, A014915.P14823196996531568361.a, A014915.P17050348260165996273.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014915

/-! ## A014915.P17050348260165996273

`(n+1)*3^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014915

/-- `(n+1)*3^n+a(n-1)` -/
def P17050348260165996273.Spec : Prop :=
  ∀ n, (P17050348260165996273.a n : ℤ) = A014915 (n + 1)

theorem P17050348260165996273.correct : P17050348260165996273.Spec := by
  intro n
  simp only [A014915, Nat.add_sub_cancel]

end A014915

/-! ## A014915.P16161230609583613005

`a(n-1)+A027471(n+2)` with `a(0)=1`
-/

namespace A014915.P16161230609583613005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A027471 (n + 2)

end

end A014915.P16161230609583613005

namespace A014915

/-- `a(n-1)+A027471(n+2)` -/
def P16161230609583613005.Spec : Prop :=
  ∀ n, P16161230609583613005.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16161230609583613005.correct : P16161230609583613005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P16161230609583613005.a, A014915.P17050348260165996273.a] [A027471, A027471.P8490952223029099495.a]

end A014915

/-! ## A014915.P13144886021854814050

`((2*(n+1)-1)*3^(n+1)+1)/4`
-/

namespace A014915.P13144886021854814050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 1) * (3 ^ (n + 1) : ℤ) + 1 : ℚ) / 4

end

end A014915.P13144886021854814050

namespace A014915

/-- `((2*(n+1)-1)*3^(n+1)+1)/4` -/
def P13144886021854814050.Spec : Prop :=
  ∀ n, P13144886021854814050.a n = (A014915 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13144886021854814050.correct : P13144886021854814050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014915, Nat.add_sub_cancel, A014915.P13144886021854814050.a, A014915.P17050348260165996273.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014915, Nat.add_sub_cancel, A014915.P13144886021854814050.a, A014915.P17050348260165996273.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014915

/-! ## A014915.P3416444346913086107

`6*a(n-1)-9*a(n-2)+1` with `a(0)=1, a(1)=7`
-/

namespace A014915.P3416444346913086107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  6 * a (n - 1) - 9 * a (n - 2) + 1

end

end A014915.P3416444346913086107

namespace A014915

/-- `6*a(n-1)-9*a(n-2)+1` -/
def P3416444346913086107.Spec : Prop :=
  ∀ n, P3416444346913086107.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3416444346913086107.correct : P3416444346913086107.Spec := by
  sequence_tactic Tactics.keepers_merged [A014915] [A014915.P3416444346913086107.a, A014915.P17050348260165996273.a] []

end A014915

/-! ## A014915.P5433333787456114985

`∑[ogf(1/(1-6x+9x^2))]`
-/

namespace A014915.P5433333787456114985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014915.P5433333787456114985

namespace A014915

/-- `∑[ogf(1/(1-6x+9x^2))]` -/
def P5433333787456114985.Spec : Prop :=
  ∀ n, P5433333787456114985.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5433333787456114985.correct : P5433333787456114985.Spec := by
  sequence_tactic Tactics.keepers_merged [A014915] [A014915.P5433333787456114985.f1, A014915.P5433333787456114985.a, A014915.P17050348260165996273.a] []

end A014915

/-! ## A014915.P18105868366086781923

`∑[(3/n+3)*a(n-1)]` with `a(0)=1`
-/

namespace A014915.P18105868366086781923
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (3 / (n : ℚ) + 3) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014915.P18105868366086781923

namespace A014915

/-- `∑[(3/n+3)*a(n-1)]` -/
def P18105868366086781923.Spec : Prop :=
  ∀ n, P18105868366086781923.a n = (A014915 (n + 1) : ℚ)

end A014915

/-! ## A014915.P17375022294377832862

`∑[(n+1)*∑[3*a(n-1)]]` with `a(0)=1, a(1)=2`
-/

namespace A014915.P17375022294377832862
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014915.P17375022294377832862

namespace A014915

/-- `∑[(n+1)*∑[3*a(n-1)]]` -/
def P17375022294377832862.Spec : Prop :=
  ∀ n, (P17375022294377832862.a n : ℤ) = A014915 (n + 1)

end A014915

/-! ## A014915.P9864690703517680958

`∑[∑[A081038(n)]]`
-/

namespace A014915.P9864690703517680958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081038 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014915.P9864690703517680958

namespace A014915

/-- `∑[∑[A081038(n)]]` -/
def P9864690703517680958.Spec : Prop :=
  ∀ n, P9864690703517680958.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9864690703517680958.correct : P9864690703517680958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P9864690703517680958.f2, A014915.P9864690703517680958.f1, A014915.P9864690703517680958.a, A014915.P17050348260165996273.a] [A081038, A081038.P1359929740942902440.a]

end A014915

/-! ## A014915.P9393907276336278822

`∑[A027471(n+2)]`
-/

namespace A014915.P9393907276336278822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014915.P9393907276336278822

namespace A014915

/-- `∑[A027471(n+2)]` -/
def P9393907276336278822.Spec : Prop :=
  ∀ n, P9393907276336278822.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9393907276336278822.correct : P9393907276336278822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P9393907276336278822.f1, A014915.P9393907276336278822.a, A014915.P17050348260165996273.a] [A027471, A027471.P8490952223029099495.a]

end A014915

/-! ## A014915.P5125031374568899572

`Δ[A121365(n+3)]`
-/

namespace A014915.P5125031374568899572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121365 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014915.P5125031374568899572

namespace A014915

/-- `Δ[A121365(n+3)]` -/
def P5125031374568899572.Spec : Prop :=
  ∀ n, P5125031374568899572.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5125031374568899572.correct : P5125031374568899572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P5125031374568899572.f1, A014915.P5125031374568899572.a, A014915.P17050348260165996273.a] [A121365, A121365.P3487118667794837779.a]

end A014915

/-! ## A014915.P8784101015150210443

`∑[A211231(2*n)]`
-/

namespace A014915.P8784101015150210443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211231 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014915.P8784101015150210443

namespace A014915

/-- `∑[A211231(2*n)]` -/
def P8784101015150210443.Spec : Prop :=
  ∀ n, P8784101015150210443.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8784101015150210443.correct : P8784101015150210443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P8784101015150210443.f1, A014915.P8784101015150210443.a, A014915.P17050348260165996273.a] [A211231, A211231.P13879152462410851049.a]

end A014915

/-! ## A014915.P5021487927943683404

`∑{#}[n, C(n, #)*A113070(#)]`
-/

namespace A014915.P5021487927943683404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A113070 k

end

end A014915.P5021487927943683404

namespace A014915

/-- `∑{#}[n, C(n, #)*A113070(#)]` -/
def P5021487927943683404.Spec : Prop :=
  ∀ n, P5021487927943683404.a n = A014915 (n + 1)

end A014915

/-! ## A014915.P7205703205141717914

`A029858(n+1)+3*a(n-1)+1` with `a(0)=1`
-/

namespace A014915.P7205703205141717914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029858 (n + 1) + (3 * a (n - 1) + 1)

end

end A014915.P7205703205141717914

namespace A014915

/-- `A029858(n+1)+3*a(n-1)+1` -/
def P7205703205141717914.Spec : Prop :=
  ∀ n, P7205703205141717914.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7205703205141717914.correct : P7205703205141717914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P7205703205141717914.a, A014915.P17050348260165996273.a] [A029858, A029858.P4049020238019730915.a]

end A014915

/-! ## A014915.P16419936829346830636

`A088581(n)+A029858(n+1)`
-/

namespace A014915.P16419936829346830636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088581 n + A029858 (n + 1)

end

end A014915.P16419936829346830636

namespace A014915

/-- `A088581(n)+A029858(n+1)` -/
def P16419936829346830636.Spec : Prop :=
  ∀ n, P16419936829346830636.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16419936829346830636.correct : P16419936829346830636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P16419936829346830636.a, A014915.P17050348260165996273.a] [A029858, A029858.P4049020238019730915.a, A088581, A088581.P14113992032455164395.a]

end A014915

/-! ## A014915.P2452549413044592220

`A392266(n+2)-A003462(n+2)`
-/

namespace A014915.P2452549413044592220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392266 (n + 2) - A003462 (n + 2)

end

end A014915.P2452549413044592220

namespace A014915

/-- `A392266(n+2)-A003462(n+2)` -/
def P2452549413044592220.Spec : Prop :=
  ∀ n, P2452549413044592220.a n = A014915 (n + 1)

end A014915

/-! ## A014915.P16355309571409397598

`2*A261064(n+1)-A000340(n)`
-/

namespace A014915.P16355309571409397598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A261064 (n + 1) - A000340 n

end

end A014915.P16355309571409397598

namespace A014915

/-- `2*A261064(n+1)-A000340(n)` -/
def P16355309571409397598.Spec : Prop :=
  ∀ n, P16355309571409397598.a n = A014915 (n + 1)

end A014915

/-! ## A014915.P13452439580232202202

`A111277(n+1)+n*A007051(n+1)`
-/

namespace A014915.P13452439580232202202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111277 (n + 1) + (n : ℤ) * A007051 (n + 1)

end

end A014915.P13452439580232202202

namespace A014915

/-- `A111277(n+1)+n*A007051(n+1)` -/
def P13452439580232202202.Spec : Prop :=
  ∀ n, P13452439580232202202.a n = A014915 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13452439580232202202.correct : P13452439580232202202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014915] [A014915.P13452439580232202202.a, A014915.P17050348260165996273.a] [A007051, A007051.P7538091996316338365.a, A111277, A111277.P12980364291347629386.a]

end A014915

/-! ## A014915.P7590320768164185840

`floor(A088581(n+1)/3)`
-/

namespace A014915.P7590320768164185840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A088581 (n + 1) : ℚ) / 3⌋

end

end A014915.P7590320768164185840

namespace A014915

/-- `floor(A088581(n+1)/3)` -/
def P7590320768164185840.Spec : Prop :=
  ∀ n, P7590320768164185840.a n = A014915 (n + 1)

end A014915

/-! ## A014915.P2140354659806696313

`A289399(n+1)/A229277(n+1)*A081038(n)`
-/

namespace A014915.P2140354659806696313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289399 (n + 1) : ℚ) / (A229277 (n + 1) : ℚ) * (A081038 n : ℚ)

end

end A014915.P2140354659806696313

namespace A014915

/-- `A289399(n+1)/A229277(n+1)*A081038(n)` -/
def P2140354659806696313.Spec : Prop :=
  ∀ n, P2140354659806696313.a n = (A014915 (n + 1) : ℚ)

end A014915

/-!
# A014916: a(1)=1, a(n) = n*4^(n-1) + a(n-1).

The programs for A014916, the canonical program `A014916.P17170461074989688543` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014916 has offset 1).

The definition of A014916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*4^n+a(n-1)` (program `A014916.P17170461074989688543`, by `A014916.P17170461074989688543.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014916.P17121314907095988417

`ogf(1/(1-9x+24x^2-16x^3))`
-/

namespace A014916.P17121314907095988417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 24, -16] n

end

end A014916.P17121314907095988417

namespace A014916

/-- `ogf(1/(1-9x+24x^2-16x^3))` -/
def P17121314907095988417.Spec : Prop :=
  ∀ n, P17121314907095988417.a n = A014916 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17121314907095988417.correct : P17121314907095988417.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014916, Nat.add_sub_cancel, A014916.P17121314907095988417.a, A014916.P17170461074989688543.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014916

/-! ## A014916.P17170461074989688543

`(n+1)*4^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014916

/-- `(n+1)*4^n+a(n-1)` -/
def P17170461074989688543.Spec : Prop :=
  ∀ n, (P17170461074989688543.a n : ℤ) = A014916 (n + 1)

theorem P17170461074989688543.correct : P17170461074989688543.Spec := by
  intro n
  simp only [A014916, Nat.add_sub_cancel]

end A014916

/-! ## A014916.P609370921019736420

`8*a(n-1)-16*a(n-2)+1` with `a(0)=1, a(1)=9`
-/

namespace A014916.P609370921019736420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  8 * a (n - 1) - 16 * a (n - 2) + 1

end

end A014916.P609370921019736420

namespace A014916

/-- `8*a(n-1)-16*a(n-2)+1` -/
def P609370921019736420.Spec : Prop :=
  ∀ n, P609370921019736420.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P609370921019736420.correct : P609370921019736420.Spec := by
  sequence_tactic Tactics.keepers_merged [A014916] [A014916.P609370921019736420.a, A014916.P17170461074989688543.a] []

end A014916

/-! ## A014916.P7373369797353500787

`(4^(n+1)*(3*(n+1)-1)+1)/9`
-/

namespace A014916.P7373369797353500787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ (n + 1) : ℤ) * ((3 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 9

end

end A014916.P7373369797353500787

namespace A014916

/-- `(4^(n+1)*(3*(n+1)-1)+1)/9` -/
def P7373369797353500787.Spec : Prop :=
  ∀ n, P7373369797353500787.a n = (A014916 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7373369797353500787.correct : P7373369797353500787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014916, Nat.add_sub_cancel, A014916.P7373369797353500787.a, A014916.P17170461074989688543.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014916, Nat.add_sub_cancel, A014916.P7373369797353500787.a, A014916.P17170461074989688543.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014916

/-! ## A014916.P18366145460286631266

`∑[ogf(1/(1-8x+16x^2))]`
-/

namespace A014916.P18366145460286631266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 16] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P18366145460286631266

namespace A014916

/-- `∑[ogf(1/(1-8x+16x^2))]` -/
def P18366145460286631266.Spec : Prop :=
  ∀ n, P18366145460286631266.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18366145460286631266.correct : P18366145460286631266.Spec := by
  sequence_tactic Tactics.keepers_merged [A014916] [A014916.P18366145460286631266.f1, A014916.P18366145460286631266.a, A014916.P17170461074989688543.a] []

end A014916

/-! ## A014916.P14989826997816865198

`or(1, ∑[(n+1)*4^n])`
-/

namespace A014916.P14989826997816865198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * 4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014916.P14989826997816865198

namespace A014916

/-- `or(1, ∑[(n+1)*4^n])` -/
def P14989826997816865198.Spec : Prop :=
  ∀ n, (P14989826997816865198.a n : ℤ) = A014916 (n + 1)

end A014916

/-! ## A014916.P5456611812753440221

`∑[(4/n+4)*a(n-1)]` with `a(0)=1`
-/

namespace A014916.P5456611812753440221
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 / (n : ℚ) + 4) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P5456611812753440221

namespace A014916

/-- `∑[(4/n+4)*a(n-1)]` -/
def P5456611812753440221.Spec : Prop :=
  ∀ n, P5456611812753440221.a n = (A014916 (n + 1) : ℚ)

end A014916

/-! ## A014916.P18333364565665967234

`∑[(n+1)*∑[4*a(n-1)]]` with `a(0)=1, a(1)=3`
-/

namespace A014916.P18333364565665967234
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P18333364565665967234

namespace A014916

/-- `∑[(n+1)*∑[4*a(n-1)]]` -/
def P18333364565665967234.Spec : Prop :=
  ∀ n, (P18333364565665967234.a n : ℤ) = A014916 (n + 1)

end A014916

/-! ## A014916.P5699878001341526566

`A045883(Δ[n²])`
-/

namespace A014916.P5699878001341526566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045883 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A014916.P5699878001341526566

namespace A014916

/-- `A045883(Δ[n²])` -/
def P5699878001341526566.Spec : Prop :=
  ∀ n, P5699878001341526566.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5699878001341526566.correct : P5699878001341526566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P5699878001341526566.f1, A014916.P5699878001341526566.a, A014916.P17170461074989688543.a] [A045883, A045883.P18250751842134863464.a]

end A014916

/-! ## A014916.P15690271050757260282

`A140787(Δ[n²])`
-/

namespace A014916.P15690271050757260282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140787 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A014916.P15690271050757260282

namespace A014916

/-- `A140787(Δ[n²])` -/
def P15690271050757260282.Spec : Prop :=
  ∀ n, P15690271050757260282.a n = A014916 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15690271050757260282.correct : P15690271050757260282.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A014916] [A014916.P15690271050757260282.f1, A014916.P15690271050757260282.a, A014916.P17170461074989688543.a] [A140787, A140787.P11595686962298845275.a]

end A014916

/-! ## A014916.P15830492383714371601

`∑[∑[A081039(n)]]`
-/

namespace A014916.P15830492383714371601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081039 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P15830492383714371601

namespace A014916

/-- `∑[∑[A081039(n)]]` -/
def P15830492383714371601.Spec : Prop :=
  ∀ n, P15830492383714371601.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15830492383714371601.correct : P15830492383714371601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P15830492383714371601.f2, A014916.P15830492383714371601.f1, A014916.P15830492383714371601.a, A014916.P17170461074989688543.a] [A081039, A081039.P1369208469889220478.a]

end A014916

/-! ## A014916.P13703210263858887659

`∑[A002697(n+1)]`
-/

namespace A014916.P13703210263858887659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002697 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P13703210263858887659

namespace A014916

/-- `∑[A002697(n+1)]` -/
def P13703210263858887659.Spec : Prop :=
  ∀ n, P13703210263858887659.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13703210263858887659.correct : P13703210263858887659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P13703210263858887659.f1, A014916.P13703210263858887659.a, A014916.P17170461074989688543.a] [A002697, A002697.P1935225976950990343.a]

end A014916

/-! ## A014916.P5301393040105682095

`Δ[A378727(n+1)]`
-/

namespace A014916.P5301393040105682095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014916.P5301393040105682095

namespace A014916

/-- `Δ[A378727(n+1)]` -/
def P5301393040105682095.Spec : Prop :=
  ∀ n, P5301393040105682095.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5301393040105682095.correct : P5301393040105682095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P5301393040105682095.f1, A014916.P5301393040105682095.a, A014916.P17170461074989688543.a] [A378727, A378727.P887667836572898787.a]

end A014916

/-! ## A014916.P3027845188769604598

`∑[A001792(2*n)]`
-/

namespace A014916.P3027845188769604598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P3027845188769604598

namespace A014916

/-- `∑[A001792(2*n)]` -/
def P3027845188769604598.Spec : Prop :=
  ∀ n, P3027845188769604598.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3027845188769604598.correct : P3027845188769604598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P3027845188769604598.f1, A014916.P3027845188769604598.a, A014916.P17170461074989688543.a] [A001792, A001792.P8277491211121309808.a]

end A014916

/-! ## A014916.P11661217259922480589

`∑[A134353(2*n)]`
-/

namespace A014916.P11661217259922480589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134353 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P11661217259922480589

namespace A014916

/-- `∑[A134353(2*n)]` -/
def P11661217259922480589.Spec : Prop :=
  ∀ n, P11661217259922480589.a n = A014916 (n + 1)

end A014916

/-! ## A014916.P15592402172240062393

`∑[∑[A106472(2*n)]]`
-/

namespace A014916.P15592402172240062393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106472 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P15592402172240062393

namespace A014916

/-- `∑[∑[A106472(2*n)]]` -/
def P15592402172240062393.Spec : Prop :=
  ∀ n, P15592402172240062393.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15592402172240062393.correct : P15592402172240062393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P15592402172240062393.f2, A014916.P15592402172240062393.f1, A014916.P15592402172240062393.a, A014916.P17170461074989688543.a] [A106472, A106472.P13877967675338357069.a]

end A014916

/-! ## A014916.P8143574943021170622

`∑[record[A235789(n+1)]]`
-/

namespace A014916.P8143574943021170622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235789 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P8143574943021170622

namespace A014916

/-- `∑[record[A235789(n+1)]]` -/
def P8143574943021170622.Spec : Prop :=
  ∀ n, P8143574943021170622.a n = A014916 (n + 1)

end A014916

/-! ## A014916.P3986191431731343969

`∑[A322284(2*n+1)]`
-/

namespace A014916.P3986191431731343969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322284 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014916.P3986191431731343969

namespace A014916

/-- `∑[A322284(2*n+1)]` -/
def P3986191431731343969.Spec : Prop :=
  ∀ n, P3986191431731343969.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3986191431731343969.correct : P3986191431731343969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P3986191431731343969.f1, A014916.P3986191431731343969.a, A014916.P17170461074989688543.a] [A322284, A322284.P18142658197256458487.a]

end A014916

/-! ## A014916.P6527832128461192049

`∑[A132750(2*n)]-n`
-/

namespace A014916.P6527832128461192049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132750 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A014916.P6527832128461192049

namespace A014916

/-- `∑[A132750(2*n)]-n` -/
def P6527832128461192049.Spec : Prop :=
  ∀ n, P6527832128461192049.a n = A014916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6527832128461192049.correct : P6527832128461192049.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014916] [A014916.P6527832128461192049.f1, A014916.P6527832128461192049.a, A014916.P17170461074989688543.a] [A132750, A132750.P10656850674830085946.a]

end A014916

/-! ## A014916.P6261973220747178505

`2*A127985(2*n)+1`
-/

namespace A014916.P6261973220747178505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A127985 (2 * n) + 1

end

end A014916.P6261973220747178505

namespace A014916

/-- `2*A127985(2*n)+1` -/
def P6261973220747178505.Spec : Prop :=
  ∀ n, P6261973220747178505.a n = A014916 (n + 1)

end A014916

/-!
# A014917: a(1)=1, a(n) = n*5^(n-1) + a(n-1).

The programs for A014917, the canonical program `A014917.P14012178171995207792` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014917 has offset 1).

The definition of A014917 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*5^n+a(n-1)` (program `A014917.P14012178171995207792`, by `A014917.P14012178171995207792.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014917.P10658091777672845101

`ogf(1/(1-11x+35x^2-25x^3))`
-/

namespace A014917.P10658091777672845101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -11, 35, -25] n

end

end A014917.P10658091777672845101

namespace A014917

/-- `ogf(1/(1-11x+35x^2-25x^3))` -/
def P10658091777672845101.Spec : Prop :=
  ∀ n, P10658091777672845101.a n = A014917 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10658091777672845101.correct : P10658091777672845101.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014917, Nat.add_sub_cancel, A014917.P10658091777672845101.a, A014917.P14012178171995207792.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014917

/-! ## A014917.P14012178171995207792

`(n+1)*5^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014917

/-- `(n+1)*5^n+a(n-1)` -/
def P14012178171995207792.Spec : Prop :=
  ∀ n, (P14012178171995207792.a n : ℤ) = A014917 (n + 1)

theorem P14012178171995207792.correct : P14012178171995207792.Spec := by
  intro n
  simp only [A014917, Nat.add_sub_cancel]

end A014917

/-! ## A014917.P14888581964982615300

`10*a(n-1)-25*a(n-2)+1` with `a(0)=1, a(1)=11`
-/

namespace A014917.P14888581964982615300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  10 * a (n - 1) - 25 * a (n - 2) + 1

end

end A014917.P14888581964982615300

namespace A014917

/-- `10*a(n-1)-25*a(n-2)+1` -/
def P14888581964982615300.Spec : Prop :=
  ∀ n, P14888581964982615300.a n = A014917 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14888581964982615300.correct : P14888581964982615300.Spec := by
  sequence_tactic Tactics.keepers_merged [A014917] [A014917.P14888581964982615300.a, A014917.P14012178171995207792.a] []

end A014917

/-! ## A014917.P14902247169642261351

`∑[ogf(1/(1-10x+25x^2))]`
-/

namespace A014917.P14902247169642261351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 25] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014917.P14902247169642261351

namespace A014917

/-- `∑[ogf(1/(1-10x+25x^2))]` -/
def P14902247169642261351.Spec : Prop :=
  ∀ n, P14902247169642261351.a n = A014917 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14902247169642261351.correct : P14902247169642261351.Spec := by
  sequence_tactic Tactics.keepers_merged [A014917] [A014917.P14902247169642261351.f1, A014917.P14902247169642261351.a, A014917.P14012178171995207792.a] []

end A014917

/-! ## A014917.P1722200348800795170

`∑[(1+n)*5^n]`
-/

namespace A014917.P1722200348800795170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * 5 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014917.P1722200348800795170

namespace A014917

/-- `∑[(1+n)*5^n]` -/
def P1722200348800795170.Spec : Prop :=
  ∀ n, (P1722200348800795170.a n : ℤ) = A014917 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1722200348800795170.correct : P1722200348800795170.Spec := by
  sequence_tactic Tactics.keepers_merged [A014917] [A014917.P1722200348800795170.f1, A014917.P1722200348800795170.a, A014917.P14012178171995207792.a] []

end A014917

/-! ## A014917.P8661445505700896031

`∑[(5/n+5)*a(n-1)]` with `a(0)=1`
-/

namespace A014917.P8661445505700896031
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (5 / (n : ℚ) + 5) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014917.P8661445505700896031

namespace A014917

/-- `∑[(5/n+5)*a(n-1)]` -/
def P8661445505700896031.Spec : Prop :=
  ∀ n, P8661445505700896031.a n = (A014917 (n + 1) : ℚ)

end A014917

/-! ## A014917.P17557104366213261492

`∑[(n+1)*∑[5*a(n-1)]]` with `a(0)=1, a(1)=4`
-/

namespace A014917.P17557104366213261492
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  5 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014917.P17557104366213261492

namespace A014917

/-- `∑[(n+1)*∑[5*a(n-1)]]` -/
def P17557104366213261492.Spec : Prop :=
  ∀ n, (P17557104366213261492.a n : ℤ) = A014917 (n + 1)

end A014917

/-! ## A014917.P2358031418727289302

`A259669(∑[n+1])`
-/

namespace A014917.P2358031418727289302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259669 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014917.P2358031418727289302

namespace A014917

/-- `A259669(∑[n+1])` -/
def P2358031418727289302.Spec : Prop :=
  ∀ n, P2358031418727289302.a n = A014917 (n + 1)

end A014917

/-! ## A014917.P11195355486290574450

`Δ[A378728(n+1)]`
-/

namespace A014917.P11195355486290574450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014917.P11195355486290574450

namespace A014917

/-- `Δ[A378728(n+1)]` -/
def P11195355486290574450.Spec : Prop :=
  ∀ n, P11195355486290574450.a n = A014917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11195355486290574450.correct : P11195355486290574450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014917] [A014917.P11195355486290574450.f1, A014917.P11195355486290574450.a, A014917.P14012178171995207792.a] [A378728, A378728.P5571620223108738075.a]

end A014917

/-! ## A014917.P16426670171670814892

`∑[∑[2*A081040(n)]]/2`
-/

namespace A014917.P16426670171670814892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081040 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A014917.P16426670171670814892

namespace A014917

/-- `∑[∑[2*A081040(n)]]/2` -/
def P16426670171670814892.Spec : Prop :=
  ∀ n, P16426670171670814892.a n = (A014917 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16426670171670814892.correct : P16426670171670814892.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A014917] [A014917.P16426670171670814892.f2, A014917.P16426670171670814892.f1, A014917.P16426670171670814892.a, A014917.P14012178171995207792.a] [A081040, A081040.P7680930885365442905.a]

end A014917

/-! ## A014917.P3372922025127298532

`∑[A212699(n+1)/2]/2`
-/

namespace A014917.P3372922025127298532
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212699 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) / 2

end

end A014917.P3372922025127298532

namespace A014917

/-- `∑[A212699(n+1)/2]/2` -/
def P3372922025127298532.Spec : Prop :=
  ∀ n, P3372922025127298532.a n = (A014917 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3372922025127298532.correct : P3372922025127298532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014917] [A014917.P3372922025127298532.f1, A014917.P3372922025127298532.a, A014917.P14012178171995207792.a] [A212699, A212699.P12628470739363750558.a]

end A014917

/-! ## A014917.P15861517510082986284

`A104891(n)+5*a(n-1)+1` with `a(0)=1`
-/

namespace A014917.P15861517510082986284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A104891 n + (5 * a (n - 1) + 1)

end

end A014917.P15861517510082986284

namespace A014917

/-- `A104891(n)+5*a(n-1)+1` -/
def P15861517510082986284.Spec : Prop :=
  ∀ n, P15861517510082986284.a n = A014917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15861517510082986284.correct : P15861517510082986284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014917] [A014917.P15861517510082986284.a, A014917.P14012178171995207792.a] [A104891, A104891.P2863939410417364905.a]

end A014917

/-! ## A014917.P9538880290344554886

`∑[A000351(n)]+∑[A036291(n)]`
-/

namespace A014917.P9538880290344554886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036291 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A014917.P9538880290344554886

namespace A014917

/-- `∑[A000351(n)]+∑[A036291(n)]` -/
def P9538880290344554886.Spec : Prop :=
  ∀ n, P9538880290344554886.a n = A014917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9538880290344554886.correct : P9538880290344554886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014917] [A014917.P9538880290344554886.f1, A014917.P9538880290344554886.f2, A014917.P9538880290344554886.a, A014917.P14012178171995207792.a] [A000351, A000351.P3157381177678935815.a, A036291, A036291.P15305288486312192511.a]

end A014917

/-! ## A014917.P10056981151918015357

`A378728(n+2)-A378728(n+1)`
-/

namespace A014917.P10056981151918015357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378728 (n + 2) - A378728 (n + 1)

end

end A014917.P10056981151918015357

namespace A014917

/-- `A378728(n+2)-A378728(n+1)` -/
def P10056981151918015357.Spec : Prop :=
  ∀ n, P10056981151918015357.a n = A014917 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10056981151918015357.correct : P10056981151918015357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014917] [A014917.P10056981151918015357.a, A014917.P14012178171995207792.a] [A378728, A378728.P5571620223108738075.a]

end A014917

/-! ## A014917.P5520568914777296242

`∑[A212699(n+1)]/4`
-/

namespace A014917.P5520568914777296242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212699 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A014917.P5520568914777296242

namespace A014917

/-- `∑[A212699(n+1)]/4` -/
def P5520568914777296242.Spec : Prop :=
  ∀ n, P5520568914777296242.a n = (A014917 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5520568914777296242.correct : P5520568914777296242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014917] [A014917.P5520568914777296242.f1, A014917.P5520568914777296242.a, A014917.P14012178171995207792.a] [A212699, A212699.P12628470739363750558.a]

end A014917

/-!
# A014918: a(1)=1, a(n) = n*6^(n-1) + a(n-1).

The programs for A014918, the canonical program `A014918.P15570188699609285388` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014918 has offset 1).

The definition of A014918 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*6^n+a(n-1)` (program `A014918.P15570188699609285388`, by `A014918.P15570188699609285388.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014918.P2285291666183878182

`ogf(1/(1-13x+48x^2-36x^3))`
-/

namespace A014918.P2285291666183878182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -13, 48, -36] n

end

end A014918.P2285291666183878182

namespace A014918

/-- `ogf(1/(1-13x+48x^2-36x^3))` -/
def P2285291666183878182.Spec : Prop :=
  ∀ n, P2285291666183878182.a n = A014918 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2285291666183878182.correct : P2285291666183878182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014918, Nat.add_sub_cancel, A014918.P2285291666183878182.a, A014918.P15570188699609285388.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014918

/-! ## A014918.P15570188699609285388

`(n+1)*6^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014918

/-- `(n+1)*6^n+a(n-1)` -/
def P15570188699609285388.Spec : Prop :=
  ∀ n, (P15570188699609285388.a n : ℤ) = A014918 (n + 1)

theorem P15570188699609285388.correct : P15570188699609285388.Spec := by
  intro n
  simp only [A014918, Nat.add_sub_cancel]

end A014918

/-! ## A014918.P250654575144391543

`12*a(n-1)-36*a(n-2)+1` with `a(0)=1, a(1)=13`
-/

namespace A014918.P250654575144391543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  12 * a (n - 1) - 36 * a (n - 2) + 1

end

end A014918.P250654575144391543

namespace A014918

/-- `12*a(n-1)-36*a(n-2)+1` -/
def P250654575144391543.Spec : Prop :=
  ∀ n, P250654575144391543.a n = A014918 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P250654575144391543.correct : P250654575144391543.Spec := by
  sequence_tactic Tactics.keepers_merged [A014918] [A014918.P250654575144391543.a, A014918.P15570188699609285388.a] []

end A014918

/-! ## A014918.P7449545210656066544

`(6^(n+1)*(5*(n+1)-1)+1)/25`
-/

namespace A014918.P7449545210656066544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ (n + 1) : ℤ) * ((5 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 25

end

end A014918.P7449545210656066544

namespace A014918

/-- `(6^(n+1)*(5*(n+1)-1)+1)/25` -/
def P7449545210656066544.Spec : Prop :=
  ∀ n, P7449545210656066544.a n = (A014918 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7449545210656066544.correct : P7449545210656066544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014918, Nat.add_sub_cancel, A014918.P7449545210656066544.a, A014918.P15570188699609285388.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014918, Nat.add_sub_cancel, A014918.P7449545210656066544.a, A014918.P15570188699609285388.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014918

/-! ## A014918.P12823094566942375866

`∑[(6/n+6)*a(n-1)]` with `a(0)=1`
-/

namespace A014918.P12823094566942375866
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (6 / (n : ℚ) + 6) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014918.P12823094566942375866

namespace A014918

/-- `∑[(6/n+6)*a(n-1)]` -/
def P12823094566942375866.Spec : Prop :=
  ∀ n, P12823094566942375866.a n = (A014918 (n + 1) : ℚ)

end A014918

/-! ## A014918.P12345411525760819457

`∑[(n+1)*∑[6*a(n-1)]]` with `a(0)=1, a(1)=5`
-/

namespace A014918.P12345411525760819457
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  6 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014918.P12345411525760819457

namespace A014918

/-- `∑[(n+1)*∑[6*a(n-1)]]` -/
def P12345411525760819457.Spec : Prop :=
  ∀ n, (P12345411525760819457.a n : ℤ) = A014918 (n + 1)

end A014918

/-! ## A014918.P15032845751671496297

`∑[∑[A081041(n)]]`
-/

namespace A014918.P15032845751671496297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081041 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014918.P15032845751671496297

namespace A014918

/-- `∑[∑[A081041(n)]]` -/
def P15032845751671496297.Spec : Prop :=
  ∀ n, P15032845751671496297.a n = A014918 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15032845751671496297.correct : P15032845751671496297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014918] [A014918.P15032845751671496297.f2, A014918.P15032845751671496297.f1, A014918.P15032845751671496297.a, A014918.P15570188699609285388.a] [A081041, A081041.P9423751226135385551.a]

end A014918

/-! ## A014918.P17617052751365391750

`∑[A053469(n+1)]`
-/

namespace A014918.P17617052751365391750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053469 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014918.P17617052751365391750

namespace A014918

/-- `∑[A053469(n+1)]` -/
def P17617052751365391750.Spec : Prop :=
  ∀ n, P17617052751365391750.a n = A014918 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17617052751365391750.correct : P17617052751365391750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014918] [A014918.P17617052751365391750.f1, A014918.P17617052751365391750.a, A014918.P15570188699609285388.a] [A053469, A053469.P13890258826874513024.a]

end A014918

/-!
# A014919: Inverse of 910th cyclotomic polynomial.

The programs for A014919, there is no canonical definition to state claims against.
-/

/-! ## A014919.P15260732599375647705

`A014464(n)*A033999(n)`
-/

namespace A014919.P15260732599375647705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014464 n * A033999 n

end

end A014919.P15260732599375647705

/-! ## A014919.P11356923131909930129

`A015829(2*n)`
-/

namespace A014919.P11356923131909930129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015829 (2 * n)

end

end A014919.P11356923131909930129

/-!
# A014920: a(1)=1, a(n) = n*7^(n-1) + a(n-1).

The programs for A014920, the canonical program `A014920.P4754355597818851858` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014920 has offset 1).

The definition of A014920 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*7^n+a(n-1)` (program `A014920.P4754355597818851858`, by `A014920.P4754355597818851858.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014920.P10927941604301347130

`ogf(1/(1-15x+63x^2-49x^3))`
-/

namespace A014920.P10927941604301347130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -15, 63, -49] n

end

end A014920.P10927941604301347130

namespace A014920

/-- `ogf(1/(1-15x+63x^2-49x^3))` -/
def P10927941604301347130.Spec : Prop :=
  ∀ n, P10927941604301347130.a n = A014920 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10927941604301347130.correct : P10927941604301347130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014920, Nat.add_sub_cancel, A014920.P10927941604301347130.a, A014920.P4754355597818851858.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014920

/-! ## A014920.P4754355597818851858

`(n+1)*7^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014920

/-- `(n+1)*7^n+a(n-1)` -/
def P4754355597818851858.Spec : Prop :=
  ∀ n, (P4754355597818851858.a n : ℤ) = A014920 (n + 1)

theorem P4754355597818851858.correct : P4754355597818851858.Spec := by
  intro n
  simp only [A014920, Nat.add_sub_cancel]

end A014920

/-! ## A014920.P12351028336533562360

`14*a(n-1)-49*a(n-2)+1` with `a(0)=1, a(1)=15`
-/

namespace A014920.P12351028336533562360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  14 * a (n - 1) - 49 * a (n - 2) + 1

end

end A014920.P12351028336533562360

namespace A014920

/-- `14*a(n-1)-49*a(n-2)+1` -/
def P12351028336533562360.Spec : Prop :=
  ∀ n, P12351028336533562360.a n = A014920 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12351028336533562360.correct : P12351028336533562360.Spec := by
  sequence_tactic Tactics.keepers_merged [A014920] [A014920.P12351028336533562360.a, A014920.P4754355597818851858.a] []

end A014920

/-! ## A014920.P1408882379969818310

`1/36*(1+7^(n+1)*(6*(n+1)-1))`
-/

namespace A014920.P1408882379969818310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 36 * (1 + (7 ^ (n + 1) : ℤ) * ((6 * (n + 1) : ℤ) - 1) : ℚ)

end

end A014920.P1408882379969818310

namespace A014920

/-- `1/36*(1+7^(n+1)*(6*(n+1)-1))` -/
def P1408882379969818310.Spec : Prop :=
  ∀ n, P1408882379969818310.a n = (A014920 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1408882379969818310.correct : P1408882379969818310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014920, Nat.add_sub_cancel, A014920.P1408882379969818310.a, A014920.P4754355597818851858.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014920, Nat.add_sub_cancel, A014920.P1408882379969818310.a, A014920.P4754355597818851858.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014920

/-! ## A014920.P7076524392701491745

`∑[C(n+1, n)*7^n]`
-/

namespace A014920.P7076524392701491745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) n * 7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014920.P7076524392701491745

namespace A014920

/-- `∑[C(n+1, n)*7^n]` -/
def P7076524392701491745.Spec : Prop :=
  ∀ n, (P7076524392701491745.a n : ℤ) = A014920 (n + 1)

end A014920

/-! ## A014920.P12383708591511511045

`∑[(and(7^n, -2)+1)*(n+1)]`
-/

namespace A014920.P12383708591511511045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.land (7 ^ n : ℤ) (-2) + 1) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014920.P12383708591511511045

namespace A014920

/-- `∑[(and(7^n, -2)+1)*(n+1)]` -/
def P12383708591511511045.Spec : Prop :=
  ∀ n, P12383708591511511045.a n = A014920 (n + 1)

end A014920

/-! ## A014920.P13441037069795948828

`∑[(n+1)*∑[7*a(n-1)]]` with `a(0)=1, a(1)=6`
-/

namespace A014920.P13441037069795948828
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n f2 =>
  7 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014920.P13441037069795948828

namespace A014920

/-- `∑[(n+1)*∑[7*a(n-1)]]` -/
def P13441037069795948828.Spec : Prop :=
  ∀ n, (P13441037069795948828.a n : ℤ) = A014920 (n + 1)

end A014920

/-! ## A014920.P13059821379139252397

`∑[∑[A081042(n)]]`
-/

namespace A014920.P13059821379139252397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081042 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014920.P13059821379139252397

namespace A014920

/-- `∑[∑[A081042(n)]]` -/
def P13059821379139252397.Spec : Prop :=
  ∀ n, P13059821379139252397.a n = A014920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13059821379139252397.correct : P13059821379139252397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014920] [A014920.P13059821379139252397.f2, A014920.P13059821379139252397.f1, A014920.P13059821379139252397.a, A014920.P4754355597818851858.a] [A081042, A081042.P16499635649780765402.a]

end A014920

/-! ## A014920.P5974628401922055907

`∑[A027473(n+1)]`
-/

namespace A014920.P5974628401922055907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014920.P5974628401922055907

namespace A014920

/-- `∑[A027473(n+1)]` -/
def P5974628401922055907.Spec : Prop :=
  ∀ n, P5974628401922055907.a n = A014920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5974628401922055907.correct : P5974628401922055907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014920] [A014920.P5974628401922055907.f1, A014920.P5974628401922055907.a, A014920.P4754355597818851858.a] [A027473, A027473.P14162763558740844376.a]

end A014920

/-! ## A014920.P13563375922463905778

`∑[(A224331(n+1)+n+1)/2]`
-/

namespace A014920.P13563375922463905778
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224331 (n + 1) + (n + 1 : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014920.P13563375922463905778

namespace A014920

/-- `∑[(A224331(n+1)+n+1)/2]` -/
def P13563375922463905778.Spec : Prop :=
  ∀ n, P13563375922463905778.a n = (A014920 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13563375922463905778.correct : P13563375922463905778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014920] [A014920.P13563375922463905778.f1, A014920.P13563375922463905778.a, A014920.P4754355597818851858.a] [A224331, A224331.P15223608677765705135.a]

end A014920

/-! ## A014920.P4167517610040643333

`∑[(n+1)*A208704(n+1)]/4`
-/

namespace A014920.P4167517610040643333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A208704 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A014920.P4167517610040643333

namespace A014920

/-- `∑[(n+1)*A208704(n+1)]/4` -/
def P4167517610040643333.Spec : Prop :=
  ∀ n, P4167517610040643333.a n = (A014920 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4167517610040643333.correct : P4167517610040643333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014920] [A014920.P4167517610040643333.f1, A014920.P4167517610040643333.a, A014920.P4754355597818851858.a] [A208704, A208704.P8210822804906090689.a]

end A014920

/-! ## A014920.P18038260837040469799

`∑[A212701(n+1)]/6`
-/

namespace A014920.P18038260837040469799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212701 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 6

end

end A014920.P18038260837040469799

namespace A014920

/-- `∑[A212701(n+1)]/6` -/
def P18038260837040469799.Spec : Prop :=
  ∀ n, P18038260837040469799.a n = (A014920 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18038260837040469799.correct : P18038260837040469799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014920] [A014920.P18038260837040469799.f1, A014920.P18038260837040469799.a, A014920.P4754355597818851858.a] [A212701, A212701.P1816457451779834583.a]

end A014920

/-!
# A014921: a(1)=1, a(n) = n*8^(n-1) + a(n-1).

The programs for A014921, the canonical program `A014921.P1643784030665844445` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014921 has offset 1).

The definition of A014921 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*8^n+a(n-1)` (program `A014921.P1643784030665844445`, by `A014921.P1643784030665844445.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014921.P6032835785129692493

`ogf(1/(1-17x+80x^2-64x^3))`
-/

namespace A014921.P6032835785129692493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -17, 80, -64] n

end

end A014921.P6032835785129692493

namespace A014921

/-- `ogf(1/(1-17x+80x^2-64x^3))` -/
def P6032835785129692493.Spec : Prop :=
  ∀ n, P6032835785129692493.a n = A014921 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6032835785129692493.correct : P6032835785129692493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014921, Nat.add_sub_cancel, A014921.P6032835785129692493.a, A014921.P1643784030665844445.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014921

/-! ## A014921.P1643784030665844445

`(n+1)*8^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014921

/-- `(n+1)*8^n+a(n-1)` -/
def P1643784030665844445.Spec : Prop :=
  ∀ n, (P1643784030665844445.a n : ℤ) = A014921 (n + 1)

theorem P1643784030665844445.correct : P1643784030665844445.Spec := by
  intro n
  simp only [A014921, Nat.add_sub_cancel]

end A014921

/-! ## A014921.P5102969618265811047

`16*a(n-1)-64*a(n-2)+1` with `a(0)=1, a(1)=17`
-/

namespace A014921.P5102969618265811047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  16 * a (n - 1) - 64 * a (n - 2) + 1

end

end A014921.P5102969618265811047

namespace A014921

/-- `16*a(n-1)-64*a(n-2)+1` -/
def P5102969618265811047.Spec : Prop :=
  ∀ n, P5102969618265811047.a n = A014921 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5102969618265811047.correct : P5102969618265811047.Spec := by
  sequence_tactic Tactics.keepers_merged [A014921] [A014921.P5102969618265811047.a, A014921.P1643784030665844445.a] []

end A014921

/-! ## A014921.P15397445295827052164

`(1+(7*(n+1)-1)*8^(n+1))/49`
-/

namespace A014921.P15397445295827052164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + ((7 * (n + 1) : ℤ) - 1) * (8 ^ (n + 1) : ℤ) : ℚ) / 49

end

end A014921.P15397445295827052164

namespace A014921

/-- `(1+(7*(n+1)-1)*8^(n+1))/49` -/
def P15397445295827052164.Spec : Prop :=
  ∀ n, P15397445295827052164.a n = (A014921 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15397445295827052164.correct : P15397445295827052164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014921, Nat.add_sub_cancel, A014921.P15397445295827052164.a, A014921.P1643784030665844445.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014921, Nat.add_sub_cancel, A014921.P15397445295827052164.a, A014921.P1643784030665844445.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014921

/-! ## A014921.P10741524226438202352

`∑[8^n*C(n+1, n)]`
-/

namespace A014921.P10741524226438202352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014921.P10741524226438202352

namespace A014921

/-- `∑[8^n*C(n+1, n)]` -/
def P10741524226438202352.Spec : Prop :=
  ∀ n, (P10741524226438202352.a n : ℤ) = A014921 (n + 1)

end A014921

/-! ## A014921.P2291639710924622203

`xor(1, ∑[(n+1)*8^n])+1`
-/

namespace A014921.P2291639710924622203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * 8 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A014921.P2291639710924622203

namespace A014921

/-- `xor(1, ∑[(n+1)*8^n])+1` -/
def P2291639710924622203.Spec : Prop :=
  ∀ n, (P2291639710924622203.a n : ℤ) = A014921 (n + 1)

end A014921

/-! ## A014921.P15663062500570165024

`∑[(8/n+8)*a(n-1)]` with `a(0)=1`
-/

namespace A014921.P15663062500570165024
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (8 / (n : ℚ) + 8) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014921.P15663062500570165024

namespace A014921

/-- `∑[(8/n+8)*a(n-1)]` -/
def P15663062500570165024.Spec : Prop :=
  ∀ n, P15663062500570165024.a n = (A014921 (n + 1) : ℚ)

end A014921

/-! ## A014921.P9125399440442183627

`∑[(n+1)*∑[8*a(n-1)]]` with `a(0)=1, a(1)=7`
-/

namespace A014921.P9125399440442183627
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f2 =>
  8 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014921.P9125399440442183627

namespace A014921

/-- `∑[(n+1)*∑[8*a(n-1)]]` -/
def P9125399440442183627.Spec : Prop :=
  ∀ n, (P9125399440442183627.a n : ℤ) = A014921 (n + 1)

end A014921

/-! ## A014921.P1264298123019358043

`∑[∑[A081043(n)]]`
-/

namespace A014921.P1264298123019358043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081043 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014921.P1264298123019358043

namespace A014921

/-- `∑[∑[A081043(n)]]` -/
def P1264298123019358043.Spec : Prop :=
  ∀ n, P1264298123019358043.a n = A014921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1264298123019358043.correct : P1264298123019358043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014921] [A014921.P1264298123019358043.f2, A014921.P1264298123019358043.f1, A014921.P1264298123019358043.a, A014921.P1643784030665844445.a] [A081043, A081043.P2274608152886810755.a]

end A014921

/-! ## A014921.P3952302353431811526

`∑[A053539(n+1)]`
-/

namespace A014921.P3952302353431811526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014921.P3952302353431811526

namespace A014921

/-- `∑[A053539(n+1)]` -/
def P3952302353431811526.Spec : Prop :=
  ∀ n, P3952302353431811526.a n = A014921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3952302353431811526.correct : P3952302353431811526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014921] [A014921.P3952302353431811526.f1, A014921.P3952302353431811526.a, A014921.P1643784030665844445.a] [A053539, A053539.P12297489494819513465.a]

end A014921

/-! ## A014921.P3131851334174423988

`∑[(n+1)*A001018(n)]`
-/

namespace A014921.P3131851334174423988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001018 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014921.P3131851334174423988

namespace A014921

/-- `∑[(n+1)*A001018(n)]` -/
def P3131851334174423988.Spec : Prop :=
  ∀ n, P3131851334174423988.a n = A014921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3131851334174423988.correct : P3131851334174423988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014921] [A014921.P3131851334174423988.f1, A014921.P3131851334174423988.a, A014921.P1643784030665844445.a] [A001018, A001018.P5588564631493008987.a]

end A014921

/-! ## A014921.P5718615655735943962

`∑[(n+1)*A103459(n)-n]-n`
-/

namespace A014921.P5718615655735943962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A103459 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A014921.P5718615655735943962

namespace A014921

/-- `∑[(n+1)*A103459(n)-n]-n` -/
def P5718615655735943962.Spec : Prop :=
  ∀ n, P5718615655735943962.a n = A014921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5718615655735943962.correct : P5718615655735943962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014921] [A014921.P5718615655735943962.f1, A014921.P5718615655735943962.a, A014921.P1643784030665844445.a] [A103459, A103459.P1140883576184880885.a]

end A014921

/-! ## A014921.P5694652150863166347

`∑[2*(n+1)*A131577(3*n)]+1`
-/

namespace A014921.P5694652150863166347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) * A131577 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A014921.P5694652150863166347

namespace A014921

/-- `∑[2*(n+1)*A131577(3*n)]+1` -/
def P5694652150863166347.Spec : Prop :=
  ∀ n, P5694652150863166347.a n = A014921 (n + 1)

end A014921

/-!
# A014922: Inverse of 913th cyclotomic polynomial.

The programs for A014922, there is no canonical definition to state claims against.
-/

/-! ## A014922.P13013794029327887528

`A015835(n)*A165326(n+1)`
-/

namespace A014922.P13013794029327887528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015835 n * A165326 (n + 1)

end

end A014922.P13013794029327887528

/-! ## A014922.P64266781411810647

`A016236(lt[A087565(n+1)², A003056(n)])`
-/

namespace A014922.P64266781411810647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087565 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016236 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014922.P64266781411810647

/-! ## A014922.P14564198025793252438

`A014590(n)^A000120(A316945(n+1))`
-/

namespace A014922.P14564198025793252438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014590 n : ℚ) ^ (A000120 (A316945 (n + 1)).toNat : ℤ)

end

end A014922.P14564198025793252438

/-! ## A014922.P14819223848336281439

`A014590(n)^A003056(∑[A316945(n+1)])`
-/

namespace A014922.P14819223848336281439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316945 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014590 n : ℚ) ^ (A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℤ)

end

end A014922.P14819223848336281439

/-! ## A014922.P5200718545480349024

`A014590(n)^A074378(∑[A316945(n+1)])`
-/

namespace A014922.P5200718545480349024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316945 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014590 n : ℚ) ^ (A074378 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℤ)

end

end A014922.P5200718545480349024

/-!
# A014923: a(1) = 1, a(n) = n*9^(n-1) + a(n-1).

The programs for A014923, the canonical program `A014923.P16117329642094210941` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014923 has offset 1).

The definition of A014923 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*9^n+a(n-1)` (program `A014923.P16117329642094210941`, by `A014923.P16117329642094210941.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014923.P4444838713585902392

`ogf(1/(1-19x+99x^2-81x^3))`
-/

namespace A014923.P4444838713585902392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -19, 99, -81] n

end

end A014923.P4444838713585902392

namespace A014923

/-- `ogf(1/(1-19x+99x^2-81x^3))` -/
def P4444838713585902392.Spec : Prop :=
  ∀ n, P4444838713585902392.a n = A014923 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4444838713585902392.correct : P4444838713585902392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014923, Nat.add_sub_cancel, A014923.P4444838713585902392.a, A014923.P16117329642094210941.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014923

/-! ## A014923.P16117329642094210941

`(n+1)*9^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014923

/-- `(n+1)*9^n+a(n-1)` -/
def P16117329642094210941.Spec : Prop :=
  ∀ n, (P16117329642094210941.a n : ℤ) = A014923 (n + 1)

theorem P16117329642094210941.correct : P16117329642094210941.Spec := by
  intro n
  simp only [A014923, Nat.add_sub_cancel]

end A014923

/-! ## A014923.P1182058306797498144

`18*a(n-1)-81*a(n-2)+1` with `a(0)=1, a(1)=19`
-/

namespace A014923.P1182058306797498144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  18 * a (n - 1) - 81 * a (n - 2) + 1

end

end A014923.P1182058306797498144

namespace A014923

/-- `18*a(n-1)-81*a(n-2)+1` -/
def P1182058306797498144.Spec : Prop :=
  ∀ n, P1182058306797498144.a n = A014923 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1182058306797498144.correct : P1182058306797498144.Spec := by
  sequence_tactic Tactics.keepers_merged [A014923] [A014923.P1182058306797498144.a, A014923.P16117329642094210941.a] []

end A014923

/-! ## A014923.P8876544135534149228

`(9^(n+1)*(8*(n+1)-1)+1)/64`
-/

namespace A014923.P8876544135534149228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 1) : ℤ) * ((8 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 64

end

end A014923.P8876544135534149228

namespace A014923

/-- `(9^(n+1)*(8*(n+1)-1)+1)/64` -/
def P8876544135534149228.Spec : Prop :=
  ∀ n, P8876544135534149228.a n = (A014923 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8876544135534149228.correct : P8876544135534149228.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014923, Nat.add_sub_cancel, A014923.P8876544135534149228.a, A014923.P16117329642094210941.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014923, Nat.add_sub_cancel, A014923.P8876544135534149228.a, A014923.P16117329642094210941.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014923

/-! ## A014923.P17761700330029123672

`∑[9^n*C(n+1, n)]`
-/

namespace A014923.P17761700330029123672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014923.P17761700330029123672

namespace A014923

/-- `∑[9^n*C(n+1, n)]` -/
def P17761700330029123672.Spec : Prop :=
  ∀ n, (P17761700330029123672.a n : ℤ) = A014923 (n + 1)

end A014923

/-! ## A014923.P11546292627012310641

`∑[or(char[2], (n+1)*9^n)]`
-/

namespace A014923.P11546292627012310641
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f2 j = n then 1 else 0) ((n + 1) * 9 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014923.P11546292627012310641

namespace A014923

/-- `∑[or(char[2], (n+1)*9^n)]` -/
def P11546292627012310641.Spec : Prop :=
  ∀ n, (P11546292627012310641.a n : ℤ) = A014923 (n + 1)

end A014923

/-! ## A014923.P14496202176023200063

`∑[(and(9^n, -2)+1)*(n+1)]`
-/

namespace A014923.P14496202176023200063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.land (9 ^ n : ℤ) (-2) + 1) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014923.P14496202176023200063

namespace A014923

/-- `∑[(and(9^n, -2)+1)*(n+1)]` -/
def P14496202176023200063.Spec : Prop :=
  ∀ n, P14496202176023200063.a n = A014923 (n + 1)

end A014923

/-! ## A014923.P10591344403716832971

`∑[(n+1)*∑[3*a(n-1)]²]` with `a(0)=1, a(1)=2`
-/

namespace A014923.P10591344403716832971
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014923.P10591344403716832971

namespace A014923

/-- `∑[(n+1)*∑[3*a(n-1)]²]` -/
def P10591344403716832971.Spec : Prop :=
  ∀ n, (P10591344403716832971.a n : ℤ) = A014923 (n + 1)

end A014923

/-! ## A014923.P6886673395573557031

`∑[∑[A081044(n)]]`
-/

namespace A014923.P6886673395573557031
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081044 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014923.P6886673395573557031

namespace A014923

/-- `∑[∑[A081044(n)]]` -/
def P6886673395573557031.Spec : Prop :=
  ∀ n, P6886673395573557031.a n = A014923 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6886673395573557031.correct : P6886673395573557031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014923] [A014923.P6886673395573557031.f2, A014923.P6886673395573557031.f1, A014923.P6886673395573557031.a, A014923.P16117329642094210941.a] [A081044, A081044.P15838947658385690550.a]

end A014923

/-! ## A014923.P10241917365927127179

`∑[A053540(n+1)]`
-/

namespace A014923.P10241917365927127179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014923.P10241917365927127179

namespace A014923

/-- `∑[A053540(n+1)]` -/
def P10241917365927127179.Spec : Prop :=
  ∀ n, P10241917365927127179.a n = A014923 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10241917365927127179.correct : P10241917365927127179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014923] [A014923.P10241917365927127179.f1, A014923.P10241917365927127179.a, A014923.P16117329642094210941.a] [A053540, A053540.P12933739383401930550.a]

end A014923

/-! ## A014923.P3373230421262767832

`-∑[A000244(n)²*xor(n, -1)]`
-/

namespace A014923.P3373230421262767832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n ^ 2 * Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014923.P3373230421262767832

namespace A014923

/-- `-∑[A000244(n)²*xor(n, -1)]` -/
def P3373230421262767832.Spec : Prop :=
  ∀ n, P3373230421262767832.a n = A014923 (n + 1)

end A014923

/-! ## A014923.P9321131368753856929

`∑[A001019(n)]+9*a(n-1)` with `a(0)=1`
-/

namespace A014923.P9321131368753856929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9 * a (n - 1)

end

end A014923.P9321131368753856929

namespace A014923

/-- `∑[A001019(n)]+9*a(n-1)` -/
def P9321131368753856929.Spec : Prop :=
  ∀ n, P9321131368753856929.a n = A014923 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9321131368753856929.correct : P9321131368753856929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014923] [A014923.P9321131368753856929.f1, A014923.P9321131368753856929.a, A014923.P16117329642094210941.a] [A001019, A001019.P4632907595368420400.a]

end A014923

/-! ## A014923.P4624536279516631721

`A052386(n)+9*a(n-1)+1` with `a(0)=1`
-/

namespace A014923.P4624536279516631721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052386 n + (9 * a (n - 1) + 1)

end

end A014923.P4624536279516631721

namespace A014923

/-- `A052386(n)+9*a(n-1)+1` -/
def P4624536279516631721.Spec : Prop :=
  ∀ n, P4624536279516631721.a n = A014923 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4624536279516631721.correct : P4624536279516631721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014923] [A014923.P4624536279516631721.a, A014923.P16117329642094210941.a] [A052386, A052386.P17315869528297079216.a]

end A014923

/-!
# A014924: Inverse of 915th cyclotomic polynomial.

The programs for A014924, there is no canonical definition to state claims against.
-/

/-! ## A014924.P15457914981896265821

`A015014(lt[A374758(n), A015051(n+5)])`
-/

namespace A014924.P15457914981896265821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374758 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015051 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015014 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014924.P15457914981896265821

/-!
# A014925: Number of zeros in numbers 1 to 111...1 (n+1 digits).

The programs for A014925, the canonical program `A014925.P8944675970479209917` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014925 has offset 1).

The definition of A014925 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014925.P15012802555388890334

`ogf(1/(1-21x+120x^2-100x^3))`
-/

namespace A014925.P15012802555388890334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -21, 120, -100] n

end

end A014925.P15012802555388890334

namespace A014925

/-- `ogf(1/(1-21x+120x^2-100x^3))` -/
def P15012802555388890334.Spec : Prop :=
  ∀ n, P15012802555388890334.a n = A014925 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15012802555388890334.correct : P15012802555388890334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014925, Nat.add_sub_cancel, A014925.P15012802555388890334.a, A014925.P8944675970479209917.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014925

/-! ## A014925.P8944675970479209917

`(n+1)*10^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014925

/-- `(n+1)*10^n+a(n-1)` -/
def P8944675970479209917.Spec : Prop :=
  ∀ n, (P8944675970479209917.a n : ℤ) = A014925 (n + 1)

theorem P8944675970479209917.correct : P8944675970479209917.Spec := by
  intro n
  simp only [A014925, Nat.add_sub_cancel]

end A014925

/-! ## A014925.P515355423110673658

`20*a(n-1)-100*a(n-2)+1` with `a(0)=1, a(1)=21`
-/

namespace A014925.P515355423110673658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  20 * a (n - 1) - 100 * a (n - 2) + 1

end

end A014925.P515355423110673658

namespace A014925

/-- `20*a(n-1)-100*a(n-2)+1` -/
def P515355423110673658.Spec : Prop :=
  ∀ n, P515355423110673658.a n = A014925 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P515355423110673658.correct : P515355423110673658.Spec := by
  sequence_tactic Tactics.keepers_merged [A014925] [A014925.P515355423110673658.a, A014925.P8944675970479209917.a] []

end A014925

/-! ## A014925.P16723174776016686594

`10^(n+1)*(n+2)/9-1/81*10^(n+2)+1/81`
-/

namespace A014925.P16723174776016686594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) * (n + 2) : ℚ) / 9 - (1 : ℚ) / 81 * (10 ^ (n + 2) : ℚ) + (1 : ℚ) / 81

end

end A014925.P16723174776016686594

namespace A014925

/-- `10^(n+1)*(n+2)/9-1/81*10^(n+2)+1/81` -/
def P16723174776016686594.Spec : Prop :=
  ∀ n, P16723174776016686594.a n = (A014925 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16723174776016686594.correct : P16723174776016686594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014925, Nat.add_sub_cancel, A014925.P16723174776016686594.a, A014925.P8944675970479209917.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014925, Nat.add_sub_cancel, A014925.P16723174776016686594.a, A014925.P8944675970479209917.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014925

/-! ## A014925.P3997438074275721159

`∑[10*a(n-1)]+or(2, 10*a(n-1))` with `a(0)=1`
-/

namespace A014925.P3997438074275721159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lor 2 (10 * a (n - 1))

end

end A014925.P3997438074275721159

namespace A014925

/-- `∑[10*a(n-1)]+or(2, 10*a(n-1))` -/
def P3997438074275721159.Spec : Prop :=
  ∀ n, (P3997438074275721159.a n : ℤ) = A014925 (n + 1)

end A014925

/-! ## A014925.P2525033279096863572

`∑[∑[A081045(n)]]`
-/

namespace A014925.P2525033279096863572
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014925.P2525033279096863572

namespace A014925

/-- `∑[∑[A081045(n)]]` -/
def P2525033279096863572.Spec : Prop :=
  ∀ n, P2525033279096863572.a n = A014925 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2525033279096863572.correct : P2525033279096863572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014925] [A014925.P2525033279096863572.f2, A014925.P2525033279096863572.f1, A014925.P2525033279096863572.a, A014925.P8944675970479209917.a] [A081045, A081045.P5005058808188207766.a]

end A014925

/-! ## A014925.P8061710177568711895

`∑[A053541(n+1)]`
-/

namespace A014925.P8061710177568711895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014925.P8061710177568711895

namespace A014925

/-- `∑[A053541(n+1)]` -/
def P8061710177568711895.Spec : Prop :=
  ∀ n, P8061710177568711895.a n = A014925 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8061710177568711895.correct : P8061710177568711895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014925] [A014925.P8061710177568711895.f1, A014925.P8061710177568711895.a, A014925.P8944675970479209917.a] [A053541, A053541.P11218500027747377237.a]

end A014925

/-! ## A014925.P10915553120461400697

`A033713(n+2)/9`
-/

namespace A014925.P10915553120461400697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033713 (n + 2) : ℚ) / 9

end

end A014925.P10915553120461400697

namespace A014925

/-- `A033713(n+2)/9` -/
def P10915553120461400697.Spec : Prop :=
  ∀ n, P10915553120461400697.a n = (A014925 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10915553120461400697.correct : P10915553120461400697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014925] [A014925.P10915553120461400697.a, A014925.P8944675970479209917.a] [A033713, A033713.P3396636192827446495.a]

end A014925

/-! ## A014925.P9626336570866286835

`A081541(C(n+3, 2))`
-/

namespace A014925.P9626336570866286835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081541 (Nat.choose (n + 3) 2)

end

end A014925.P9626336570866286835

namespace A014925

/-- `A081541(C(n+3, 2))` -/
def P9626336570866286835.Spec : Prop :=
  ∀ n, P9626336570866286835.a n = A014925 (n + 1)

end A014925

/-!
# A014926: a(1)=1, a(n) = n*11^(n-1) + a(n-1).

The programs for A014926, the canonical program `A014926.P15030114954730718189` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014926 has offset 1).

The definition of A014926 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*11^n+a(n-1)` (program `A014926.P15030114954730718189`, by `A014926.P15030114954730718189.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014926.P350432761091273148

`ogf(1/(1-23x+143x^2-121x^3))`
-/

namespace A014926.P350432761091273148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -23, 143, -121] n

end

end A014926.P350432761091273148

namespace A014926

/-- `ogf(1/(1-23x+143x^2-121x^3))` -/
def P350432761091273148.Spec : Prop :=
  ∀ n, P350432761091273148.a n = A014926 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P350432761091273148.correct : P350432761091273148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014926, Nat.add_sub_cancel, A014926.P350432761091273148.a, A014926.P15030114954730718189.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014926

/-! ## A014926.P15030114954730718189

`(n+1)*11^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014926

/-- `(n+1)*11^n+a(n-1)` -/
def P15030114954730718189.Spec : Prop :=
  ∀ n, (P15030114954730718189.a n : ℤ) = A014926 (n + 1)

theorem P15030114954730718189.correct : P15030114954730718189.Spec := by
  intro n
  simp only [A014926, Nat.add_sub_cancel]

end A014926

/-! ## A014926.P17553699040194502137

`22*a(n-1)-121*a(n-2)+1` with `a(0)=1, a(1)=23`
-/

namespace A014926.P17553699040194502137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  22 * a (n - 1) - 121 * a (n - 2) + 1

end

end A014926.P17553699040194502137

namespace A014926

/-- `22*a(n-1)-121*a(n-2)+1` -/
def P17553699040194502137.Spec : Prop :=
  ∀ n, P17553699040194502137.a n = A014926 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17553699040194502137.correct : P17553699040194502137.Spec := by
  sequence_tactic Tactics.keepers_merged [A014926] [A014926.P17553699040194502137.a, A014926.P15030114954730718189.a] []

end A014926

/-! ## A014926.P15916300953054535945

`(1+11^(n+1)*(10*(n+1)-1))/100`
-/

namespace A014926.P15916300953054535945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (11 ^ (n + 1) : ℤ) * ((10 * (n + 1) : ℤ) - 1) : ℚ) / 100

end

end A014926.P15916300953054535945

namespace A014926

/-- `(1+11^(n+1)*(10*(n+1)-1))/100` -/
def P15916300953054535945.Spec : Prop :=
  ∀ n, P15916300953054535945.a n = (A014926 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15916300953054535945.correct : P15916300953054535945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014926, Nat.add_sub_cancel, A014926.P15916300953054535945.a, A014926.P15030114954730718189.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014926, Nat.add_sub_cancel, A014926.P15916300953054535945.a, A014926.P15030114954730718189.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014926

/-! ## A014926.P13618545257643284476

`∑[11^n*C(n+1, n)]`
-/

namespace A014926.P13618545257643284476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014926.P13618545257643284476

namespace A014926

/-- `∑[11^n*C(n+1, n)]` -/
def P13618545257643284476.Spec : Prop :=
  ∀ n, (P13618545257643284476.a n : ℤ) = A014926 (n + 1)

end A014926

/-! ## A014926.P82417100098013434

`∑[record[11^col(n)]*(n+1)]`
-/

namespace A014926.P82417100098013434
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ SequenceMachineLib.triCol n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014926.P82417100098013434

namespace A014926

/-- `∑[record[11^col(n)]*(n+1)]` -/
def P82417100098013434.Spec : Prop :=
  ∀ n, (P82417100098013434.a n : ℤ) = A014926 (n + 1)

end A014926

/-! ## A014926.P10311235394264866938

`∑[(n+1)%211*11^n]`
-/

namespace A014926.P10311235394264866938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 211 * 11 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014926.P10311235394264866938

namespace A014926

/-- `∑[(n+1)%211*11^n]` -/
def P10311235394264866938.Spec : Prop :=
  ∀ n, (P10311235394264866938.a n : ℤ) = A014926 (n + 1)

end A014926

/-! ## A014926.P4088906344512747221

`∑[11*a(n-1)]+11*a(n-1)` with `a(0)=1`
-/

namespace A014926.P4088906344512747221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 11 * a (n - 1)

end

end A014926.P4088906344512747221

namespace A014926

/-- `∑[11*a(n-1)]+11*a(n-1)` -/
def P4088906344512747221.Spec : Prop :=
  ∀ n, (P4088906344512747221.a n : ℤ) = A014926 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4088906344512747221.correct : P4088906344512747221.Spec := by
  sequence_tactic Tactics.keepers_merged [A014926] [A014926.P4088906344512747221.f1, A014926.P4088906344512747221.a, A014926.P15030114954730718189.a] []

end A014926

/-! ## A014926.P18446576136734471221

`∑[A081127(1+n)]`
-/

namespace A014926.P18446576136734471221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081127 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014926.P18446576136734471221

namespace A014926

/-- `∑[A081127(1+n)]` -/
def P18446576136734471221.Spec : Prop :=
  ∀ n, P18446576136734471221.a n = A014926 (n + 1)

end A014926

/-!
# A014927: a(1)=1, a(n) = n*12^(n-1) + a(n-1).

The programs for A014927, the canonical program `A014927.P11149999103174870358` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014927 has offset 1).

The definition of A014927 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*12^n+a(n-1)` (program `A014927.P11149999103174870358`, by `A014927.P11149999103174870358.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014927.P5480322326653330164

`ogf(1/(1-25x+168x^2-144x^3))`
-/

namespace A014927.P5480322326653330164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -25, 168, -144] n

end

end A014927.P5480322326653330164

namespace A014927

/-- `ogf(1/(1-25x+168x^2-144x^3))` -/
def P5480322326653330164.Spec : Prop :=
  ∀ n, P5480322326653330164.a n = A014927 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5480322326653330164.correct : P5480322326653330164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014927, Nat.add_sub_cancel, A014927.P5480322326653330164.a, A014927.P11149999103174870358.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014927

/-! ## A014927.P11149999103174870358

`(n+1)*12^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014927

/-- `(n+1)*12^n+a(n-1)` -/
def P11149999103174870358.Spec : Prop :=
  ∀ n, (P11149999103174870358.a n : ℤ) = A014927 (n + 1)

theorem P11149999103174870358.correct : P11149999103174870358.Spec := by
  intro n
  simp only [A014927, Nat.add_sub_cancel]

end A014927

/-! ## A014927.P9875504106432958608

`24*a(n-1)-144*a(n-2)+1` with `a(0)=1, a(1)=25`
-/

namespace A014927.P9875504106432958608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  24 * a (n - 1) - 144 * a (n - 2) + 1

end

end A014927.P9875504106432958608

namespace A014927

/-- `24*a(n-1)-144*a(n-2)+1` -/
def P9875504106432958608.Spec : Prop :=
  ∀ n, P9875504106432958608.a n = A014927 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9875504106432958608.correct : P9875504106432958608.Spec := by
  sequence_tactic Tactics.keepers_merged [A014927] [A014927.P9875504106432958608.a, A014927.P11149999103174870358.a] []

end A014927

/-! ## A014927.P17589514318705406576

`(1+12^(n+1)*(11*(n+1)-1))/121`
-/

namespace A014927.P17589514318705406576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (12 ^ (n + 1) : ℤ) * ((11 * (n + 1) : ℤ) - 1) : ℚ) / 121

end

end A014927.P17589514318705406576

namespace A014927

/-- `(1+12^(n+1)*(11*(n+1)-1))/121` -/
def P17589514318705406576.Spec : Prop :=
  ∀ n, P17589514318705406576.a n = (A014927 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17589514318705406576.correct : P17589514318705406576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014927, Nat.add_sub_cancel, A014927.P17589514318705406576.a, A014927.P11149999103174870358.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014927, Nat.add_sub_cancel, A014927.P17589514318705406576.a, A014927.P11149999103174870358.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014927

/-! ## A014927.P15056352627441639792

`∑[runs[row(n)]*12^n]`
-/

namespace A014927.P15056352627441639792
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) * 12 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014927.P15056352627441639792

namespace A014927

/-- `∑[runs[row(n)]*12^n]` -/
def P15056352627441639792.Spec : Prop :=
  ∀ n, (P15056352627441639792.a n : ℤ) = A014927 (n + 1)

end A014927

/-! ## A014927.P4847313099333404420

`or(1, ∑[(1+n)*12^n])`
-/

namespace A014927.P4847313099333404420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * 12 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014927.P4847313099333404420

namespace A014927

/-- `or(1, ∑[(1+n)*12^n])` -/
def P4847313099333404420.Spec : Prop :=
  ∀ n, (P4847313099333404420.a n : ℤ) = A014927 (n + 1)

end A014927

/-! ## A014927.P15625245033989544749

`∑[12^n*C(n+1, n)]`
-/

namespace A014927.P15625245033989544749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014927.P15625245033989544749

namespace A014927

/-- `∑[12^n*C(n+1, n)]` -/
def P15625245033989544749.Spec : Prop :=
  ∀ n, (P15625245033989544749.a n : ℤ) = A014927 (n + 1)

end A014927

/-! ## A014927.P4067497389279368127

`∑[12*(n+1)/n*a(n-1)]` with `a(0)=1`
-/

namespace A014927.P4067497389279368127
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (12 * (n + 1) : ℚ) / (n : ℚ) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014927.P4067497389279368127

namespace A014927

/-- `∑[12*(n+1)/n*a(n-1)]` -/
def P4067497389279368127.Spec : Prop :=
  ∀ n, P4067497389279368127.a n = (A014927 (n + 1) : ℚ)

end A014927

/-! ## A014927.P7649908196515831008

`∑[12*a(n-1)]+12*a(n-1)` with `a(0)=1`
-/

namespace A014927.P7649908196515831008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  12 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 12 * a (n - 1)

end

end A014927.P7649908196515831008

namespace A014927

/-- `∑[12*a(n-1)]+12*a(n-1)` -/
def P7649908196515831008.Spec : Prop :=
  ∀ n, (P7649908196515831008.a n : ℤ) = A014927 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7649908196515831008.correct : P7649908196515831008.Spec := by
  sequence_tactic Tactics.keepers_merged [A014927] [A014927.P7649908196515831008.f1, A014927.P7649908196515831008.a, A014927.P11149999103174870358.a] []

end A014927

/-! ## A014927.P7982544801646353951

`∑[A081128(n+1)]`
-/

namespace A014927.P7982544801646353951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081128 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014927.P7982544801646353951

namespace A014927

/-- `∑[A081128(n+1)]` -/
def P7982544801646353951.Spec : Prop :=
  ∀ n, P7982544801646353951.a n = A014927 (n + 1)

end A014927

/-!
# A014928: a(1)=1, a(n) = n*13^(n-1) + a(n-1).

The programs for A014928, the canonical program `A014928.P125425600227514863` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014928 has offset 1).

The definition of A014928 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*13^n+a(n-1)` (program `A014928.P125425600227514863`, by `A014928.P125425600227514863.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014928.P13474801071768918759

`ogf(1/(1-27x+195x^2-169x^3))`
-/

namespace A014928.P13474801071768918759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -27, 195, -169] n

end

end A014928.P13474801071768918759

namespace A014928

/-- `ogf(1/(1-27x+195x^2-169x^3))` -/
def P13474801071768918759.Spec : Prop :=
  ∀ n, P13474801071768918759.a n = A014928 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13474801071768918759.correct : P13474801071768918759.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014928, Nat.add_sub_cancel, A014928.P13474801071768918759.a, A014928.P125425600227514863.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014928

/-! ## A014928.P125425600227514863

`(n+1)*13^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014928

/-- `(n+1)*13^n+a(n-1)` -/
def P125425600227514863.Spec : Prop :=
  ∀ n, (P125425600227514863.a n : ℤ) = A014928 (n + 1)

theorem P125425600227514863.correct : P125425600227514863.Spec := by
  intro n
  simp only [A014928, Nat.add_sub_cancel]

end A014928

/-! ## A014928.P2073930312789955582

`26*a(n-1)-169*a(n-2)+1` with `a(0)=1, a(1)=27`
-/

namespace A014928.P2073930312789955582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 27] fun n a =>
  26 * a (n - 1) - 169 * a (n - 2) + 1

end

end A014928.P2073930312789955582

namespace A014928

/-- `26*a(n-1)-169*a(n-2)+1` -/
def P2073930312789955582.Spec : Prop :=
  ∀ n, P2073930312789955582.a n = A014928 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2073930312789955582.correct : P2073930312789955582.Spec := by
  sequence_tactic Tactics.keepers_merged [A014928] [A014928.P2073930312789955582.a, A014928.P125425600227514863.a] []

end A014928

/-! ## A014928.P1705798328915443432

`(13^(n+1)*(12*(n+1)-1)+1)/144`
-/

namespace A014928.P1705798328915443432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((13 ^ (n + 1) : ℤ) * ((12 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 144

end

end A014928.P1705798328915443432

namespace A014928

/-- `(13^(n+1)*(12*(n+1)-1)+1)/144` -/
def P1705798328915443432.Spec : Prop :=
  ∀ n, P1705798328915443432.a n = (A014928 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1705798328915443432.correct : P1705798328915443432.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014928, Nat.add_sub_cancel, A014928.P1705798328915443432.a, A014928.P125425600227514863.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014928, Nat.add_sub_cancel, A014928.P1705798328915443432.a, A014928.P125425600227514863.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014928

/-! ## A014928.P8356820133680844823

`∑[13*a(n-1)/n*(n+1)]` with `a(0)=1`
-/

namespace A014928.P8356820133680844823
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  13 * f1 (n - 1) / (n : ℚ) * (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014928.P8356820133680844823

namespace A014928

/-- `∑[13*a(n-1)/n*(n+1)]` -/
def P8356820133680844823.Spec : Prop :=
  ∀ n, P8356820133680844823.a n = (A014928 (n + 1) : ℚ)

end A014928

/-! ## A014928.P16049242757439256494

`∑[13*a(n-1)]+13*a(n-1)` with `a(0)=1`
-/

namespace A014928.P16049242757439256494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  13 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 13 * a (n - 1)

end

end A014928.P16049242757439256494

namespace A014928

/-- `∑[13*a(n-1)]+13*a(n-1)` -/
def P16049242757439256494.Spec : Prop :=
  ∀ n, (P16049242757439256494.a n : ℤ) = A014928 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16049242757439256494.correct : P16049242757439256494.Spec := by
  sequence_tactic Tactics.keepers_merged [A014928] [A014928.P16049242757439256494.f1, A014928.P16049242757439256494.a, A014928.P125425600227514863.a] []

end A014928

/-! ## A014928.P16396705719374475778

`∑[(1+n)*A001022(n)]`
-/

namespace A014928.P16396705719374475778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A001022 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014928.P16396705719374475778

namespace A014928

/-- `∑[(1+n)*A001022(n)]` -/
def P16396705719374475778.Spec : Prop :=
  ∀ n, P16396705719374475778.a n = A014928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16396705719374475778.correct : P16396705719374475778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014928] [A014928.P16396705719374475778.f1, A014928.P16396705719374475778.a, A014928.P125425600227514863.a] [A001022, A001022.P3547963708719749738.a]

end A014928

/-! ## A014928.P11110112564062213744

`∑[13^n*A000027(n+1)]`
-/

namespace A014928.P11110112564062213744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (13 ^ n : ℤ) * A000027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014928.P11110112564062213744

namespace A014928

/-- `∑[13^n*A000027(n+1)]` -/
def P11110112564062213744.Spec : Prop :=
  ∀ n, P11110112564062213744.a n = A014928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11110112564062213744.correct : P11110112564062213744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014928] [A014928.P11110112564062213744.f1, A014928.P11110112564062213744.a, A014928.P125425600227514863.a] [A000027, A000027.P10331202704469894836.a]

end A014928

/-!
# A014929: a(1)=1, a(n) = n*14^(n-1) + a(n-1).

The programs for A014929, the canonical program `A014929.P11761092065395172010` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014929 has offset 1).

The definition of A014929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*14^n+a(n-1)` (program `A014929.P11761092065395172010`, by `A014929.P11761092065395172010.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014929.P457330518137439132

`ogf(1/(1-29x+224x^2-196x^3))`
-/

namespace A014929.P457330518137439132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -29, 224, -196] n

end

end A014929.P457330518137439132

namespace A014929

/-- `ogf(1/(1-29x+224x^2-196x^3))` -/
def P457330518137439132.Spec : Prop :=
  ∀ n, P457330518137439132.a n = A014929 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P457330518137439132.correct : P457330518137439132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014929, Nat.add_sub_cancel, A014929.P457330518137439132.a, A014929.P11761092065395172010.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014929

/-! ## A014929.P11761092065395172010

`(n+1)*14^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014929

/-- `(n+1)*14^n+a(n-1)` -/
def P11761092065395172010.Spec : Prop :=
  ∀ n, (P11761092065395172010.a n : ℤ) = A014929 (n + 1)

theorem P11761092065395172010.correct : P11761092065395172010.Spec := by
  intro n
  simp only [A014929, Nat.add_sub_cancel]

end A014929

/-! ## A014929.P4088931656582601867

`28*a(n-1)-196*a(n-2)+1` with `a(0)=1, a(1)=29`
-/

namespace A014929.P4088931656582601867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 29] fun n a =>
  28 * a (n - 1) - 196 * a (n - 2) + 1

end

end A014929.P4088931656582601867

namespace A014929

/-- `28*a(n-1)-196*a(n-2)+1` -/
def P4088931656582601867.Spec : Prop :=
  ∀ n, P4088931656582601867.a n = A014929 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4088931656582601867.correct : P4088931656582601867.Spec := by
  sequence_tactic Tactics.keepers_merged [A014929] [A014929.P4088931656582601867.a, A014929.P11761092065395172010.a] []

end A014929

/-! ## A014929.P16169807740896146053

`(1+(13*(n+1)-1)*14^(n+1))/169`
-/

namespace A014929.P16169807740896146053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + ((13 * (n + 1) : ℤ) - 1) * (14 ^ (n + 1) : ℤ) : ℚ) / 169

end

end A014929.P16169807740896146053

namespace A014929

/-- `(1+(13*(n+1)-1)*14^(n+1))/169` -/
def P16169807740896146053.Spec : Prop :=
  ∀ n, P16169807740896146053.a n = (A014929 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16169807740896146053.correct : P16169807740896146053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014929, Nat.add_sub_cancel, A014929.P16169807740896146053.a, A014929.P11761092065395172010.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014929, Nat.add_sub_cancel, A014929.P16169807740896146053.a, A014929.P11761092065395172010.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014929

/-! ## A014929.P4908504685985368762

`∑[14^n*C(n+1, n)]`
-/

namespace A014929.P4908504685985368762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014929.P4908504685985368762

namespace A014929

/-- `∑[14^n*C(n+1, n)]` -/
def P4908504685985368762.Spec : Prop :=
  ∀ n, (P4908504685985368762.a n : ℤ) = A014929 (n + 1)

end A014929

/-! ## A014929.P12301253654141150672

`∑[14*a(n-1)]+14*a(n-1)` with `a(0)=1`
-/

namespace A014929.P12301253654141150672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  14 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 14 * a (n - 1)

end

end A014929.P12301253654141150672

namespace A014929

/-- `∑[14*a(n-1)]+14*a(n-1)` -/
def P12301253654141150672.Spec : Prop :=
  ∀ n, (P12301253654141150672.a n : ℤ) = A014929 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12301253654141150672.correct : P12301253654141150672.Spec := by
  sequence_tactic Tactics.keepers_merged [A014929] [A014929.P12301253654141150672.f1, A014929.P12301253654141150672.a, A014929.P11761092065395172010.a] []

end A014929

/-! ## A014929.P17974693540285328781

`∑[(n+1)*A001023(n)]`
-/

namespace A014929.P17974693540285328781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001023 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014929.P17974693540285328781

namespace A014929

/-- `∑[(n+1)*A001023(n)]` -/
def P17974693540285328781.Spec : Prop :=
  ∀ n, P17974693540285328781.a n = A014929 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17974693540285328781.correct : P17974693540285328781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014929] [A014929.P17974693540285328781.f1, A014929.P17974693540285328781.a, A014929.P11761092065395172010.a] [A001023, A001023.P6038982845282737124.a]

end A014929

/-! ## A014929.P9599709817967373514

`∑[(n+1)*A017946(2*n)]`
-/

namespace A014929.P9599709817967373514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A017946 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014929.P9599709817967373514

namespace A014929

/-- `∑[(n+1)*A017946(2*n)]` -/
def P9599709817967373514.Spec : Prop :=
  ∀ n, P9599709817967373514.a n = A014929 (n + 1)

end A014929

/-! ## A014929.P8403958651710557768

`∑[(n+1)*A017948(2*n)]`
-/

namespace A014929.P8403958651710557768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A017948 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014929.P8403958651710557768

namespace A014929

/-- `∑[(n+1)*A017948(2*n)]` -/
def P8403958651710557768.Spec : Prop :=
  ∀ n, P8403958651710557768.a n = A014929 (n + 1)

end A014929

/-! ## A014929.P13796924848961465031

`∑[(n+1)*14*a(n-1)/n]` with `a(0)=1`
-/

namespace A014929.P13796924848961465031
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 1 : ℚ) * (14 * f1 (n - 1)) / (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014929.P13796924848961465031

namespace A014929

/-- `∑[(n+1)*14*a(n-1)/n]` -/
def P13796924848961465031.Spec : Prop :=
  ∀ n, P13796924848961465031.a n = (A014929 (n + 1) : ℚ)

end A014929

/-!
# A014930: a(1)=1, a(n) = n*15^(n-1) + a(n-1).

The programs for A014930, the canonical program `A014930.P4358303885204315921` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014930 has offset 1).

The definition of A014930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*15^n+a(n-1)` (program `A014930.P4358303885204315921`, by `A014930.P4358303885204315921.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014930.P16086971493598825765

`ogf(1/(1-31x+255x^2-225x^3))`
-/

namespace A014930.P16086971493598825765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -31, 255, -225] n

end

end A014930.P16086971493598825765

namespace A014930

/-- `ogf(1/(1-31x+255x^2-225x^3))` -/
def P16086971493598825765.Spec : Prop :=
  ∀ n, P16086971493598825765.a n = A014930 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16086971493598825765.correct : P16086971493598825765.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014930, Nat.add_sub_cancel, A014930.P16086971493598825765.a, A014930.P4358303885204315921.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014930

/-! ## A014930.P4358303885204315921

`(n+1)*15^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014930

/-- `(n+1)*15^n+a(n-1)` -/
def P4358303885204315921.Spec : Prop :=
  ∀ n, (P4358303885204315921.a n : ℤ) = A014930 (n + 1)

theorem P4358303885204315921.correct : P4358303885204315921.Spec := by
  intro n
  simp only [A014930, Nat.add_sub_cancel]

end A014930

/-! ## A014930.P10056190160274212668

`30*a(n-1)-225*a(n-2)+1` with `a(0)=1, a(1)=31`
-/

namespace A014930.P10056190160274212668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 31] fun n a =>
  30 * a (n - 1) - 225 * a (n - 2) + 1

end

end A014930.P10056190160274212668

namespace A014930

/-- `30*a(n-1)-225*a(n-2)+1` -/
def P10056190160274212668.Spec : Prop :=
  ∀ n, P10056190160274212668.a n = A014930 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10056190160274212668.correct : P10056190160274212668.Spec := by
  sequence_tactic Tactics.keepers_merged [A014930] [A014930.P10056190160274212668.a, A014930.P4358303885204315921.a] []

end A014930

/-! ## A014930.P7312794681252750395

`(1+15^(n+1)*(14*(n+1)-1))/196`
-/

namespace A014930.P7312794681252750395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (15 ^ (n + 1) : ℤ) * ((14 * (n + 1) : ℤ) - 1) : ℚ) / 196

end

end A014930.P7312794681252750395

namespace A014930

/-- `(1+15^(n+1)*(14*(n+1)-1))/196` -/
def P7312794681252750395.Spec : Prop :=
  ∀ n, P7312794681252750395.a n = (A014930 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7312794681252750395.correct : P7312794681252750395.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014930, Nat.add_sub_cancel, A014930.P7312794681252750395.a, A014930.P4358303885204315921.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014930, Nat.add_sub_cancel, A014930.P7312794681252750395.a, A014930.P4358303885204315921.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014930

/-! ## A014930.P8768328037768893603

`∑[15^n*C(n+1, n)]`
-/

namespace A014930.P8768328037768893603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014930.P8768328037768893603

namespace A014930

/-- `∑[15^n*C(n+1, n)]` -/
def P8768328037768893603.Spec : Prop :=
  ∀ n, (P8768328037768893603.a n : ℤ) = A014930 (n + 1)

end A014930

/-! ## A014930.P7410857538373153812

`∑[A027475(n+2)]`
-/

namespace A014930.P7410857538373153812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027475 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014930.P7410857538373153812

namespace A014930

/-- `∑[A027475(n+2)]` -/
def P7410857538373153812.Spec : Prop :=
  ∀ n, P7410857538373153812.a n = A014930 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7410857538373153812.correct : P7410857538373153812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014930] [A014930.P7410857538373153812.f1, A014930.P7410857538373153812.a, A014930.P4358303885204315921.a] [A027475, A027475.P15107714565028445481.a]

end A014930

/-! ## A014930.P11136224829121830711

`∑[(n+1)*A001024(n)]`
-/

namespace A014930.P11136224829121830711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014930.P11136224829121830711

namespace A014930

/-- `∑[(n+1)*A001024(n)]` -/
def P11136224829121830711.Spec : Prop :=
  ∀ n, P11136224829121830711.a n = A014930 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11136224829121830711.correct : P11136224829121830711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014930] [A014930.P11136224829121830711.f1, A014930.P11136224829121830711.a, A014930.P4358303885204315921.a] [A001024, A001024.P4674574780989564658.a]

end A014930

/-!
# A014931: a(1)=1, a(n) = n*16^(n-1) + a(n-1).

The programs for A014931, the canonical program `A014931.P13759528326370373619` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014931 has offset 1).

The definition of A014931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*16^n+a(n-1)` (program `A014931.P13759528326370373619`, by `A014931.P13759528326370373619.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014931.P3393214563183483490

`ogf(1/(1-33x+288x^2-256x^3))`
-/

namespace A014931.P3393214563183483490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -33, 288, -256] n

end

end A014931.P3393214563183483490

namespace A014931

/-- `ogf(1/(1-33x+288x^2-256x^3))` -/
def P3393214563183483490.Spec : Prop :=
  ∀ n, P3393214563183483490.a n = A014931 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3393214563183483490.correct : P3393214563183483490.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014931, Nat.add_sub_cancel, A014931.P3393214563183483490.a, A014931.P13759528326370373619.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014931

/-! ## A014931.P13759528326370373619

`(n+1)*16^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014931

/-- `(n+1)*16^n+a(n-1)` -/
def P13759528326370373619.Spec : Prop :=
  ∀ n, (P13759528326370373619.a n : ℤ) = A014931 (n + 1)

theorem P13759528326370373619.correct : P13759528326370373619.Spec := by
  intro n
  simp only [A014931, Nat.add_sub_cancel]

end A014931

/-! ## A014931.P7326483992883081725

`32*a(n-1)-256*a(n-2)+1` with `a(0)=1, a(1)=33`
-/

namespace A014931.P7326483992883081725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 33] fun n a =>
  32 * a (n - 1) - 256 * a (n - 2) + 1

end

end A014931.P7326483992883081725

namespace A014931

/-- `32*a(n-1)-256*a(n-2)+1` -/
def P7326483992883081725.Spec : Prop :=
  ∀ n, P7326483992883081725.a n = A014931 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7326483992883081725.correct : P7326483992883081725.Spec := by
  sequence_tactic Tactics.keepers_merged [A014931] [A014931.P7326483992883081725.a, A014931.P13759528326370373619.a] []

end A014931

/-! ## A014931.P5531812974382899094

`(1+16^(n+1)*(15*(n+1)-1))/225`
-/

namespace A014931.P5531812974382899094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (16 ^ (n + 1) : ℤ) * ((15 * (n + 1) : ℤ) - 1) : ℚ) / 225

end

end A014931.P5531812974382899094

namespace A014931

/-- `(1+16^(n+1)*(15*(n+1)-1))/225` -/
def P5531812974382899094.Spec : Prop :=
  ∀ n, P5531812974382899094.a n = (A014931 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5531812974382899094.correct : P5531812974382899094.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014931, Nat.add_sub_cancel, A014931.P5531812974382899094.a, A014931.P13759528326370373619.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014931, Nat.add_sub_cancel, A014931.P5531812974382899094.a, A014931.P13759528326370373619.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014931

/-! ## A014931.P7499182807893870422

`∑[C(n+1, n)*16^n]`
-/

namespace A014931.P7499182807893870422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) n * 16 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014931.P7499182807893870422

namespace A014931

/-- `∑[C(n+1, n)*16^n]` -/
def P7499182807893870422.Spec : Prop :=
  ∀ n, (P7499182807893870422.a n : ℤ) = A014931 (n + 1)

end A014931

/-! ## A014931.P6182830853399853785

`∑[and((1+n)*16^n, -5)]`
-/

namespace A014931.P6182830853399853785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((1 + n) * 16 ^ n : ℤ) (-5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014931.P6182830853399853785

namespace A014931

/-- `∑[and((1+n)*16^n, -5)]` -/
def P6182830853399853785.Spec : Prop :=
  ∀ n, P6182830853399853785.a n = A014931 (n + 1)

end A014931

/-! ## A014931.P8212556205758439464

`or(1, ∑[(n+1)*(4^n)²])`
-/

namespace A014931.P8212556205758439464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (4 ^ n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014931.P8212556205758439464

namespace A014931

/-- `or(1, ∑[(n+1)*(4^n)²])` -/
def P8212556205758439464.Spec : Prop :=
  ∀ n, (P8212556205758439464.a n : ℤ) = A014931 (n + 1)

end A014931

/-! ## A014931.P15973569962402732100

`∑[gcd(n+1, n+1)*16^n]`
-/

namespace A014931.P15973569962402732100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (n + 1) * 16 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014931.P15973569962402732100

namespace A014931

/-- `∑[gcd(n+1, n+1)*16^n]` -/
def P15973569962402732100.Spec : Prop :=
  ∀ n, (P15973569962402732100.a n : ℤ) = A014931 (n + 1)

end A014931

/-! ## A014931.P10899025235455275313

`∑[record[(4^n)^(-1)^n]*(n+1)]`
-/

namespace A014931.P10899025235455275313
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) ^ ((-1) ^ n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014931.P10899025235455275313

namespace A014931

/-- `∑[record[(4^n)^(-1)^n]*(n+1)]` -/
def P10899025235455275313.Spec : Prop :=
  ∀ n, P10899025235455275313.a n = (A014931 (n + 1) : ℚ)

end A014931

/-! ## A014931.P3299038926450224730

`∑[(n+1)*∑[4*a(n-1)]²]` with `a(0)=1, a(1)=3`
-/

namespace A014931.P3299038926450224730
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014931.P3299038926450224730

namespace A014931

/-- `∑[(n+1)*∑[4*a(n-1)]²]` -/
def P3299038926450224730.Spec : Prop :=
  ∀ n, (P3299038926450224730.a n : ℤ) = A014931 (n + 1)

end A014931

/-!
# A014932: Inverse of 923rd cyclotomic polynomial.

The programs for A014932, there is no canonical definition to state claims against.
-/

/-! ## A014932.P9338204700024672214

`(-1)^n*A015855(n)`
-/

namespace A014932.P9338204700024672214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015855 n

end

end A014932.P9338204700024672214

/-! ## A014932.P1629124471673999023

`A015855(n)*A033999(n)`
-/

namespace A014932.P1629124471673999023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015855 n * A033999 n

end

end A014932.P1629124471673999023

/-! ## A014932.P3988723859103356321

`A015855(n)/A033999(n)^A007088(n)`
-/

namespace A014932.P3988723859103356321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015855 n : ℚ) / (A033999 n : ℚ) ^ (A007088 n : ℤ)

end

end A014932.P3988723859103356321

/-! ## A014932.P5399947168251006733

`A015855(n)/A033999(n)^A022344(n)`
-/

namespace A014932.P5399947168251006733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015855 n : ℚ) / (A033999 n : ℚ) ^ (A022344 n : ℤ)

end

end A014932.P5399947168251006733

/-! ## A014932.P17483888720982888715

`A015855(n)/A033999(n)^A299282(n)`
-/

namespace A014932.P17483888720982888715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015855 n : ℚ) / (A033999 n : ℚ) ^ (A299282 n : ℤ)

end

end A014932.P17483888720982888715

/-! ## A014932.P6940603854991478769

`A015855(n)/A033999(n)^A079083(n+1)`
-/

namespace A014932.P6940603854991478769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015855 n : ℚ) / (A033999 n : ℚ) ^ (A079083 (n + 1) : ℤ)

end

end A014932.P6940603854991478769

/-! ## A014932.P8507081247161276315

`A015855(n)/A033999(n)^A235266(n+1)`
-/

namespace A014932.P8507081247161276315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015855 n : ℚ) / (A033999 n : ℚ) ^ (A235266 (n + 1) : ℤ)

end

end A014932.P8507081247161276315

/-! ## A014932.P12954476556482423248

`A015855(n)/A033999(n)^A276305(n+1)`
-/

namespace A014932.P12954476556482423248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015855 n : ℚ) / (A033999 n : ℚ) ^ (A276305 (n + 1) : ℤ)

end

end A014932.P12954476556482423248

/-! ## A014932.P1204058570815417053

`round(8/A111204(1+n))`
-/

namespace A014932.P1204058570815417053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 / (A111204 (1 + n) : ℚ))

end

end A014932.P1204058570815417053

/-! ## A014932.P11983027994557420551

`(A140823(n+2)+n)%2`
-/

namespace A014932.P11983027994557420551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A140823 (n + 2) + (n : ℤ)) 2

end

end A014932.P11983027994557420551

/-!
# A014933: Inverse of 924th cyclotomic polynomial.

The programs for A014933, there is no canonical definition to state claims against.
-/

/-! ## A014933.P18285690837341275807

`A014471(gcd(2*n, A001281(n)))`
-/

namespace A014933.P18285690837341275807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014471 (Int.gcd (2 * n : ℤ) (A001281 n))

end

end A014933.P18285690837341275807

/-! ## A014933.P7185148255253026507

`A015395(A006368(n))`
-/

namespace A014933.P7185148255253026507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015395 (A006368 n).toNat

end

end A014933.P7185148255253026507

/-! ## A014933.P6069095652536604918

`A015857(2*n)`
-/

namespace A014933.P6069095652536604918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015857 (2 * n)

end

end A014933.P6069095652536604918

/-! ## A014933.P12274295980849866683

`A015725(A050724(n+1))`
-/

namespace A014933.P12274295980849866683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015725 (A050724 (n + 1)).toNat

end

end A014933.P12274295980849866683

/-!
# A014934: a(1)=1, a(n) = n*17^(n-1) + a(n-1).

The programs for A014934, the canonical program `A014934.P17999112846337091870` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014934 has offset 1).

The definition of A014934 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*17^n+a(n-1)` (program `A014934.P17999112846337091870`, by `A014934.P17999112846337091870.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014934.P11501708068273297445

`ogf(1/(1-35x+323x^2-289x^3))`
-/

namespace A014934.P11501708068273297445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -35, 323, -289] n

end

end A014934.P11501708068273297445

namespace A014934

/-- `ogf(1/(1-35x+323x^2-289x^3))` -/
def P11501708068273297445.Spec : Prop :=
  ∀ n, P11501708068273297445.a n = A014934 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11501708068273297445.correct : P11501708068273297445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014934, Nat.add_sub_cancel, A014934.P11501708068273297445.a, A014934.P17999112846337091870.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014934

/-! ## A014934.P17999112846337091870

`(n+1)*17^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014934

/-- `(n+1)*17^n+a(n-1)` -/
def P17999112846337091870.Spec : Prop :=
  ∀ n, (P17999112846337091870.a n : ℤ) = A014934 (n + 1)

theorem P17999112846337091870.correct : P17999112846337091870.Spec := by
  intro n
  simp only [A014934, Nat.add_sub_cancel]

end A014934

/-! ## A014934.P13438087006556049639

`35*a(n-1)-323*a(n-2)+289*a(n-3)` with `a(0)=1, a(1)=35, a(2)=902`
-/

namespace A014934.P13438087006556049639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 35, 902] fun n a =>
  35 * a (n - 1) - 323 * a (n - 2) + 289 * a (n - 3)

end

end A014934.P13438087006556049639

namespace A014934

/-- `35*a(n-1)-323*a(n-2)+289*a(n-3)` -/
def P13438087006556049639.Spec : Prop :=
  ∀ n, P13438087006556049639.a n = A014934 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13438087006556049639.correct : P13438087006556049639.Spec := by
  sequence_tactic Tactics.keepers_merged [A014934] [A014934.P13438087006556049639.a, A014934.P17999112846337091870.a] []

end A014934

/-! ## A014934.P16231921081048701317

`((16*(n+1)-1)*17^(n+1)+1)/256`
-/

namespace A014934.P16231921081048701317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((16 * (n + 1) : ℤ) - 1) * (17 ^ (n + 1) : ℤ) + 1 : ℚ) / 256

end

end A014934.P16231921081048701317

namespace A014934

/-- `((16*(n+1)-1)*17^(n+1)+1)/256` -/
def P16231921081048701317.Spec : Prop :=
  ∀ n, P16231921081048701317.a n = (A014934 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16231921081048701317.correct : P16231921081048701317.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014934, Nat.add_sub_cancel, A014934.P16231921081048701317.a, A014934.P17999112846337091870.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014934, Nat.add_sub_cancel, A014934.P16231921081048701317.a, A014934.P17999112846337091870.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014934

/-! ## A014934.P11088907606090539659

`∑[(n+1)*or(1, 17^n)]`
-/

namespace A014934.P11088907606090539659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.lor 1 (17 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014934.P11088907606090539659

namespace A014934

/-- `∑[(n+1)*or(1, 17^n)]` -/
def P11088907606090539659.Spec : Prop :=
  ∀ n, (P11088907606090539659.a n : ℤ) = A014934 (n + 1)

end A014934

/-! ## A014934.P10044094826126270933

`∑[17*a(n-1)]+17*a(n-1)` with `a(0)=1`
-/

namespace A014934.P10044094826126270933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  17 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 17 * a (n - 1)

end

end A014934.P10044094826126270933

namespace A014934

/-- `∑[17*a(n-1)]+17*a(n-1)` -/
def P10044094826126270933.Spec : Prop :=
  ∀ n, (P10044094826126270933.a n : ℤ) = A014934 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10044094826126270933.correct : P10044094826126270933.Spec := by
  sequence_tactic Tactics.keepers_merged [A014934] [A014934.P10044094826126270933.f1, A014934.P10044094826126270933.a, A014934.P17999112846337091870.a] []

end A014934

/-! ## A014934.P15263184665356966167

`∑[(n+1)*A001026(n)]`
-/

namespace A014934.P15263184665356966167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001026 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014934.P15263184665356966167

namespace A014934

/-- `∑[(n+1)*A001026(n)]` -/
def P15263184665356966167.Spec : Prop :=
  ∀ n, P15263184665356966167.a n = A014934 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15263184665356966167.correct : P15263184665356966167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014934] [A014934.P15263184665356966167.f1, A014934.P15263184665356966167.a, A014934.P17999112846337091870.a] [A001026, A001026.P13069715525042150975.a]

end A014934

/-!
# A014935: a(1)=1, a(n) = n*18^(n-1) + a(n-1).

The programs for A014935, the canonical program `A014935.P9977671980509739876` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014935 has offset 1).

The definition of A014935 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*18^n+a(n-1)` (program `A014935.P9977671980509739876`, by `A014935.P9977671980509739876.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014935.P12557615802776663127

`ogf(1/(1-37x+360x^2-324x^3))`
-/

namespace A014935.P12557615802776663127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -37, 360, -324] n

end

end A014935.P12557615802776663127

namespace A014935

/-- `ogf(1/(1-37x+360x^2-324x^3))` -/
def P12557615802776663127.Spec : Prop :=
  ∀ n, P12557615802776663127.a n = A014935 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12557615802776663127.correct : P12557615802776663127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014935, Nat.add_sub_cancel, A014935.P12557615802776663127.a, A014935.P9977671980509739876.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014935

/-! ## A014935.P9977671980509739876

`(n+1)*18^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014935

/-- `(n+1)*18^n+a(n-1)` -/
def P9977671980509739876.Spec : Prop :=
  ∀ n, (P9977671980509739876.a n : ℤ) = A014935 (n + 1)

theorem P9977671980509739876.correct : P9977671980509739876.Spec := by
  intro n
  simp only [A014935, Nat.add_sub_cancel]

end A014935

/-! ## A014935.P18237520575076222105

`36*a(n-1)-324*a(n-2)+1` with `a(0)=1, a(1)=37`
-/

namespace A014935.P18237520575076222105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 37] fun n a =>
  36 * a (n - 1) - 324 * a (n - 2) + 1

end

end A014935.P18237520575076222105

namespace A014935

/-- `36*a(n-1)-324*a(n-2)+1` -/
def P18237520575076222105.Spec : Prop :=
  ∀ n, P18237520575076222105.a n = A014935 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18237520575076222105.correct : P18237520575076222105.Spec := by
  sequence_tactic Tactics.keepers_merged [A014935] [A014935.P18237520575076222105.a, A014935.P9977671980509739876.a] []

end A014935

/-! ## A014935.P15215023528374639530

`(1+18^(n+1)*(17*(n+1)-1))/289`
-/

namespace A014935.P15215023528374639530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (18 ^ (n + 1) : ℤ) * ((17 * (n + 1) : ℤ) - 1) : ℚ) / 289

end

end A014935.P15215023528374639530

namespace A014935

/-- `(1+18^(n+1)*(17*(n+1)-1))/289` -/
def P15215023528374639530.Spec : Prop :=
  ∀ n, P15215023528374639530.a n = (A014935 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15215023528374639530.correct : P15215023528374639530.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014935, Nat.add_sub_cancel, A014935.P15215023528374639530.a, A014935.P9977671980509739876.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014935, Nat.add_sub_cancel, A014935.P15215023528374639530.a, A014935.P9977671980509739876.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014935

/-! ## A014935.P12210736023276160544

`∑[lcm(9^n, 2^n)*(n+1)]`
-/

namespace A014935.P12210736023276160544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (9 ^ n) (2 ^ n) * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014935.P12210736023276160544

namespace A014935

/-- `∑[lcm(9^n, 2^n)*(n+1)]` -/
def P12210736023276160544.Spec : Prop :=
  ∀ n, (P12210736023276160544.a n : ℤ) = A014935 (n + 1)

end A014935

/-! ## A014935.P5218718170731356609

`∑[18*a(n-1)]+18*a(n-1)` with `a(0)=1`
-/

namespace A014935.P5218718170731356609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  18 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 18 * a (n - 1)

end

end A014935.P5218718170731356609

namespace A014935

/-- `∑[18*a(n-1)]+18*a(n-1)` -/
def P5218718170731356609.Spec : Prop :=
  ∀ n, (P5218718170731356609.a n : ℤ) = A014935 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5218718170731356609.correct : P5218718170731356609.Spec := by
  sequence_tactic Tactics.keepers_merged [A014935] [A014935.P5218718170731356609.f1, A014935.P5218718170731356609.a, A014935.P9977671980509739876.a] []

end A014935

/-! ## A014935.P4828210704363115840

`∑[(n+1)*A001027(n)]`
-/

namespace A014935.P4828210704363115840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001027 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014935.P4828210704363115840

namespace A014935

/-- `∑[(n+1)*A001027(n)]` -/
def P4828210704363115840.Spec : Prop :=
  ∀ n, P4828210704363115840.a n = A014935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4828210704363115840.correct : P4828210704363115840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014935] [A014935.P4828210704363115840.f1, A014935.P4828210704363115840.a, A014935.P9977671980509739876.a] [A001027, A001027.P8202857041892658342.a]

end A014935

/-!
# A014936: a(1)=1, a(n) = n*19^(n-1) + a(n-1).

The programs for A014936, the canonical program `A014936.P16843115561130618825` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014936 has offset 1).

The definition of A014936 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*19^n+a(n-1)` (program `A014936.P16843115561130618825`, by `A014936.P16843115561130618825.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014936.P6550223425213319427

`ogf(1/(1-39x+399x^2-361x^3))`
-/

namespace A014936.P6550223425213319427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -39, 399, -361] n

end

end A014936.P6550223425213319427

namespace A014936

/-- `ogf(1/(1-39x+399x^2-361x^3))` -/
def P6550223425213319427.Spec : Prop :=
  ∀ n, P6550223425213319427.a n = A014936 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6550223425213319427.correct : P6550223425213319427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014936, Nat.add_sub_cancel, A014936.P6550223425213319427.a, A014936.P16843115561130618825.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014936

/-! ## A014936.P16843115561130618825

`(n+1)*19^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014936

/-- `(n+1)*19^n+a(n-1)` -/
def P16843115561130618825.Spec : Prop :=
  ∀ n, (P16843115561130618825.a n : ℤ) = A014936 (n + 1)

theorem P16843115561130618825.correct : P16843115561130618825.Spec := by
  intro n
  simp only [A014936, Nat.add_sub_cancel]

end A014936

/-! ## A014936.P7209371040990895745

`38*a(n-1)-361*a(n-2)+1` with `a(0)=1, a(1)=39`
-/

namespace A014936.P7209371040990895745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 39] fun n a =>
  38 * a (n - 1) - 361 * a (n - 2) + 1

end

end A014936.P7209371040990895745

namespace A014936

/-- `38*a(n-1)-361*a(n-2)+1` -/
def P7209371040990895745.Spec : Prop :=
  ∀ n, P7209371040990895745.a n = A014936 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7209371040990895745.correct : P7209371040990895745.Spec := by
  sequence_tactic Tactics.keepers_merged [A014936] [A014936.P7209371040990895745.a, A014936.P16843115561130618825.a] []

end A014936

/-! ## A014936.P7595244265536555664

`(1+19^(n+1)*(18*(n+1)-1))/324`
-/

namespace A014936.P7595244265536555664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (19 ^ (n + 1) : ℤ) * ((18 * (n + 1) : ℤ) - 1) : ℚ) / 324

end

end A014936.P7595244265536555664

namespace A014936

/-- `(1+19^(n+1)*(18*(n+1)-1))/324` -/
def P7595244265536555664.Spec : Prop :=
  ∀ n, P7595244265536555664.a n = (A014936 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7595244265536555664.correct : P7595244265536555664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014936, Nat.add_sub_cancel, A014936.P7595244265536555664.a, A014936.P16843115561130618825.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014936, Nat.add_sub_cancel, A014936.P7595244265536555664.a, A014936.P16843115561130618825.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014936

/-! ## A014936.P14103094424825885845

`∑[19*a(n-1)]+19*a(n-1)` with `a(0)=1`
-/

namespace A014936.P14103094424825885845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  19 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 19 * a (n - 1)

end

end A014936.P14103094424825885845

namespace A014936

/-- `∑[19*a(n-1)]+19*a(n-1)` -/
def P14103094424825885845.Spec : Prop :=
  ∀ n, (P14103094424825885845.a n : ℤ) = A014936 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14103094424825885845.correct : P14103094424825885845.Spec := by
  sequence_tactic Tactics.keepers_merged [A014936] [A014936.P14103094424825885845.f1, A014936.P14103094424825885845.a, A014936.P16843115561130618825.a] []

end A014936

/-! ## A014936.P5911995781696219718

`∑[(n+1)*A001029(n)]`
-/

namespace A014936.P5911995781696219718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014936.P5911995781696219718

namespace A014936

/-- `∑[(n+1)*A001029(n)]` -/
def P5911995781696219718.Spec : Prop :=
  ∀ n, P5911995781696219718.a n = A014936 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5911995781696219718.correct : P5911995781696219718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014936] [A014936.P5911995781696219718.f1, A014936.P5911995781696219718.a, A014936.P16843115561130618825.a] [A001029, A001029.P392232542921323933.a]

end A014936

/-! ## A014936.P11450956677014101135

`∑[(n+1)*A018032(3*n)]`
-/

namespace A014936.P11450956677014101135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A018032 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014936.P11450956677014101135

namespace A014936

/-- `∑[(n+1)*A018032(3*n)]` -/
def P11450956677014101135.Spec : Prop :=
  ∀ n, P11450956677014101135.a n = A014936 (n + 1)

end A014936

/-!
# A014937: a(1)=1, a(n) = n*20^(n-1) + a(n-1).

The programs for A014937, the canonical program `A014937.P5675298129468374492` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014937 has offset 1).

The definition of A014937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*20^n+a(n-1)` (program `A014937.P5675298129468374492`, by `A014937.P5675298129468374492.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014937.P8933513436132892676

`ogf(1/(1-41x+440x^2-400x^3))`
-/

namespace A014937.P8933513436132892676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -41, 440, -400] n

end

end A014937.P8933513436132892676

namespace A014937

/-- `ogf(1/(1-41x+440x^2-400x^3))` -/
def P8933513436132892676.Spec : Prop :=
  ∀ n, P8933513436132892676.a n = A014937 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8933513436132892676.correct : P8933513436132892676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014937, Nat.add_sub_cancel, A014937.P8933513436132892676.a, A014937.P5675298129468374492.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014937

/-! ## A014937.P5675298129468374492

`(n+1)*20^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014937

/-- `(n+1)*20^n+a(n-1)` -/
def P5675298129468374492.Spec : Prop :=
  ∀ n, (P5675298129468374492.a n : ℤ) = A014937 (n + 1)

theorem P5675298129468374492.correct : P5675298129468374492.Spec := by
  intro n
  simp only [A014937, Nat.add_sub_cancel]

end A014937

/-! ## A014937.P12387129065583513494

`40*a(n-1)-400*a(n-2)+1` with `a(0)=1, a(1)=41`
-/

namespace A014937.P12387129065583513494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 41] fun n a =>
  40 * a (n - 1) - 400 * a (n - 2) + 1

end

end A014937.P12387129065583513494

namespace A014937

/-- `40*a(n-1)-400*a(n-2)+1` -/
def P12387129065583513494.Spec : Prop :=
  ∀ n, P12387129065583513494.a n = A014937 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12387129065583513494.correct : P12387129065583513494.Spec := by
  sequence_tactic Tactics.keepers_merged [A014937] [A014937.P12387129065583513494.a, A014937.P5675298129468374492.a] []

end A014937

/-! ## A014937.P2880146277002863241

`(20^(n+1)*(19*(n+1)-1)+1)/361`
-/

namespace A014937.P2880146277002863241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((20 ^ (n + 1) : ℤ) * ((19 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 361

end

end A014937.P2880146277002863241

namespace A014937

/-- `(20^(n+1)*(19*(n+1)-1)+1)/361` -/
def P2880146277002863241.Spec : Prop :=
  ∀ n, P2880146277002863241.a n = (A014937 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2880146277002863241.correct : P2880146277002863241.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014937, Nat.add_sub_cancel, A014937.P2880146277002863241.a, A014937.P5675298129468374492.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014937, Nat.add_sub_cancel, A014937.P2880146277002863241.a, A014937.P5675298129468374492.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014937

/-! ## A014937.P2509271335676546921

`or(1, ∑[(n+1)*20^n])`
-/

namespace A014937.P2509271335676546921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * 20 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014937.P2509271335676546921

namespace A014937

/-- `or(1, ∑[(n+1)*20^n])` -/
def P2509271335676546921.Spec : Prop :=
  ∀ n, (P2509271335676546921.a n : ℤ) = A014937 (n + 1)

end A014937

/-! ## A014937.P14670069886908723611

`∑[A061650(n+1)]`
-/

namespace A014937.P14670069886908723611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014937.P14670069886908723611

namespace A014937

/-- `∑[A061650(n+1)]` -/
def P14670069886908723611.Spec : Prop :=
  ∀ n, P14670069886908723611.a n = A014937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14670069886908723611.correct : P14670069886908723611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014937] [A014937.P14670069886908723611.f1, A014937.P14670069886908723611.a, A014937.P5675298129468374492.a] [A061650, A061650.P2202765968851866652.a]

end A014937

/-! ## A014937.P519581762907234268

`∑[(1+n)*A009964(n)]`
-/

namespace A014937.P519581762907234268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A009964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014937.P519581762907234268

namespace A014937

/-- `∑[(1+n)*A009964(n)]` -/
def P519581762907234268.Spec : Prop :=
  ∀ n, P519581762907234268.a n = A014937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P519581762907234268.correct : P519581762907234268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014937] [A014937.P519581762907234268.f1, A014937.P519581762907234268.a, A014937.P5675298129468374492.a] [A009964, A009964.P4172866360070751422.a]

end A014937

/-!
# A014938: a(1)=1, a(n) = n*21^(n-1) + a(n-1).

The programs for A014938, the canonical program `A014938.P13238858108974149183` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014938 has offset 1).

The definition of A014938 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*21^n+a(n-1)` (program `A014938.P13238858108974149183`, by `A014938.P13238858108974149183.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014938.P6891220909899627787

`ogf(1/(1-43x+483x^2-441x^3))`
-/

namespace A014938.P6891220909899627787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -43, 483, -441] n

end

end A014938.P6891220909899627787

namespace A014938

/-- `ogf(1/(1-43x+483x^2-441x^3))` -/
def P6891220909899627787.Spec : Prop :=
  ∀ n, P6891220909899627787.a n = A014938 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6891220909899627787.correct : P6891220909899627787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014938, Nat.add_sub_cancel, A014938.P6891220909899627787.a, A014938.P13238858108974149183.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014938

/-! ## A014938.P13238858108974149183

`(n+1)*21^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014938

/-- `(n+1)*21^n+a(n-1)` -/
def P13238858108974149183.Spec : Prop :=
  ∀ n, (P13238858108974149183.a n : ℤ) = A014938 (n + 1)

theorem P13238858108974149183.correct : P13238858108974149183.Spec := by
  intro n
  simp only [A014938, Nat.add_sub_cancel]

end A014938

/-! ## A014938.P13855703675100069012

`42*a(n-1)-441*a(n-2)+1` with `a(0)=1, a(1)=43`
-/

namespace A014938.P13855703675100069012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 43] fun n a =>
  42 * a (n - 1) - 441 * a (n - 2) + 1

end

end A014938.P13855703675100069012

namespace A014938

/-- `42*a(n-1)-441*a(n-2)+1` -/
def P13855703675100069012.Spec : Prop :=
  ∀ n, P13855703675100069012.a n = A014938 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13855703675100069012.correct : P13855703675100069012.Spec := by
  sequence_tactic Tactics.keepers_merged [A014938] [A014938.P13855703675100069012.a, A014938.P13238858108974149183.a] []

end A014938

/-! ## A014938.P184149802050187090

`(1+21^(n+1)*(20*(n+1)-1))/400`
-/

namespace A014938.P184149802050187090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (21 ^ (n + 1) : ℤ) * ((20 * (n + 1) : ℤ) - 1) : ℚ) / 400

end

end A014938.P184149802050187090

namespace A014938

/-- `(1+21^(n+1)*(20*(n+1)-1))/400` -/
def P184149802050187090.Spec : Prop :=
  ∀ n, P184149802050187090.a n = (A014938 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P184149802050187090.correct : P184149802050187090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014938, Nat.add_sub_cancel, A014938.P184149802050187090.a, A014938.P13238858108974149183.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014938, Nat.add_sub_cancel, A014938.P184149802050187090.a, A014938.P13238858108974149183.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014938

/-! ## A014938.P2185818644296003891

`∑[21^n*C(n+1, n)]`
-/

namespace A014938.P2185818644296003891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  21 ^ n * Nat.choose (n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014938.P2185818644296003891

namespace A014938

/-- `∑[21^n*C(n+1, n)]` -/
def P2185818644296003891.Spec : Prop :=
  ∀ n, (P2185818644296003891.a n : ℤ) = A014938 (n + 1)

end A014938

/-! ## A014938.P5440860547152539402

`∑[21*a(n-1)]+21*a(n-1)` with `a(0)=1`
-/

namespace A014938.P5440860547152539402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  21 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 21 * a (n - 1)

end

end A014938.P5440860547152539402

namespace A014938

/-- `∑[21*a(n-1)]+21*a(n-1)` -/
def P5440860547152539402.Spec : Prop :=
  ∀ n, (P5440860547152539402.a n : ℤ) = A014938 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5440860547152539402.correct : P5440860547152539402.Spec := by
  sequence_tactic Tactics.keepers_merged [A014938] [A014938.P5440860547152539402.f1, A014938.P5440860547152539402.a, A014938.P13238858108974149183.a] []

end A014938

/-! ## A014938.P12699286078199938347

`∑[(n+1)*A009965(n)]`
-/

namespace A014938.P12699286078199938347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A009965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014938.P12699286078199938347

namespace A014938

/-- `∑[(n+1)*A009965(n)]` -/
def P12699286078199938347.Spec : Prop :=
  ∀ n, P12699286078199938347.a n = A014938 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12699286078199938347.correct : P12699286078199938347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014938] [A014938.P12699286078199938347.f1, A014938.P12699286078199938347.a, A014938.P13238858108974149183.a] [A009965, A009965.P13848697580637964592.a]

end A014938

/-!
# A014939: Inverse of 930th cyclotomic polynomial.

The programs for A014939, there is no canonical definition to state claims against.
-/

/-! ## A014939.P12334927245907744186

`A014474(n)*A033999(n)`
-/

namespace A014939.P12334927245907744186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014474 n * A033999 n

end

end A014939.P12334927245907744186

/-! ## A014939.P11639795436243257805

`A015869(2*n)`
-/

namespace A014939.P11639795436243257805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015869 (2 * n)

end

end A014939.P11639795436243257805

/-! ## A014939.P6060263949449986862

`A014879(A274933(n+1))`
-/

namespace A014939.P6060263949449986862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014879 (A274933 (n + 1)).toNat

end

end A014939.P6060263949449986862

/-! ## A014939.P9579727150900524262

`A015239(A182049(n+1))`
-/

namespace A014939.P9579727150900524262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015239 (A182049 (n + 1)).toNat

end

end A014939.P9579727150900524262

/-! ## A014939.P18334949277178239159

`A015299(A281091(n+1))`
-/

namespace A014939.P18334949277178239159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015299 (A281091 (n + 1)).toNat

end

end A014939.P18334949277178239159

/-!
# A014940: a(1)=1, a(n) = n*22^(n-1) + a(n-1).

The programs for A014940, the canonical program `A014940.P5377746581735965324` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014940 has offset 1).

The definition of A014940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*22^n+a(n-1)` (program `A014940.P5377746581735965324`, by `A014940.P5377746581735965324.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014940.P4716853630798941246

`ogf(1/(1-45x+528x^2-484x^3))`
-/

namespace A014940.P4716853630798941246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -45, 528, -484] n

end

end A014940.P4716853630798941246

namespace A014940

/-- `ogf(1/(1-45x+528x^2-484x^3))` -/
def P4716853630798941246.Spec : Prop :=
  ∀ n, P4716853630798941246.a n = A014940 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4716853630798941246.correct : P4716853630798941246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014940, Nat.add_sub_cancel, A014940.P4716853630798941246.a, A014940.P5377746581735965324.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014940

/-! ## A014940.P5377746581735965324

`(n+1)*22^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014940

/-- `(n+1)*22^n+a(n-1)` -/
def P5377746581735965324.Spec : Prop :=
  ∀ n, (P5377746581735965324.a n : ℤ) = A014940 (n + 1)

theorem P5377746581735965324.correct : P5377746581735965324.Spec := by
  intro n
  simp only [A014940, Nat.add_sub_cancel]

end A014940

/-! ## A014940.P6410173870764086919

`44*a(n-1)-484*a(n-2)+1` with `a(0)=1, a(1)=45`
-/

namespace A014940.P6410173870764086919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 45] fun n a =>
  44 * a (n - 1) - 484 * a (n - 2) + 1

end

end A014940.P6410173870764086919

namespace A014940

/-- `44*a(n-1)-484*a(n-2)+1` -/
def P6410173870764086919.Spec : Prop :=
  ∀ n, P6410173870764086919.a n = A014940 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6410173870764086919.correct : P6410173870764086919.Spec := by
  sequence_tactic Tactics.keepers_merged [A014940] [A014940.P6410173870764086919.a, A014940.P5377746581735965324.a] []

end A014940

/-! ## A014940.P13949888117922904151

`(1+22^(n+1)*(21*(n+1)-1))/441`
-/

namespace A014940.P13949888117922904151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (22 ^ (n + 1) : ℤ) * ((21 * (n + 1) : ℤ) - 1) : ℚ) / 441

end

end A014940.P13949888117922904151

namespace A014940

/-- `(1+22^(n+1)*(21*(n+1)-1))/441` -/
def P13949888117922904151.Spec : Prop :=
  ∀ n, P13949888117922904151.a n = (A014940 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13949888117922904151.correct : P13949888117922904151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014940, Nat.add_sub_cancel, A014940.P13949888117922904151.a, A014940.P5377746581735965324.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014940, Nat.add_sub_cancel, A014940.P13949888117922904151.a, A014940.P5377746581735965324.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014940

/-! ## A014940.P3262101287003764602

`∑[22*a(n-1)]+22*a(n-1)` with `a(0)=1`
-/

namespace A014940.P3262101287003764602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  22 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 22 * a (n - 1)

end

end A014940.P3262101287003764602

namespace A014940

/-- `∑[22*a(n-1)]+22*a(n-1)` -/
def P3262101287003764602.Spec : Prop :=
  ∀ n, (P3262101287003764602.a n : ℤ) = A014940 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3262101287003764602.correct : P3262101287003764602.Spec := by
  sequence_tactic Tactics.keepers_merged [A014940] [A014940.P3262101287003764602.f1, A014940.P3262101287003764602.a, A014940.P5377746581735965324.a] []

end A014940

/-! ## A014940.P8658586502427079866

`∑[(n+1)*A009966(n)]`
-/

namespace A014940.P8658586502427079866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A009966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014940.P8658586502427079866

namespace A014940

/-- `∑[(n+1)*A009966(n)]` -/
def P8658586502427079866.Spec : Prop :=
  ∀ n, P8658586502427079866.a n = A014940 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8658586502427079866.correct : P8658586502427079866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014940] [A014940.P8658586502427079866.f1, A014940.P8658586502427079866.a, A014940.P5377746581735965324.a] [A009966, A009966.P9226435468646209523.a]

end A014940

/-! ## A014940.P16010267229473925443

`∑[∑[A001792(n)]*11^n]`
-/

namespace A014940.P16010267229473925443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (11 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014940.P16010267229473925443

namespace A014940

/-- `∑[∑[A001792(n)]*11^n]` -/
def P16010267229473925443.Spec : Prop :=
  ∀ n, P16010267229473925443.a n = A014940 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16010267229473925443.correct : P16010267229473925443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014940] [A014940.P16010267229473925443.f2, A014940.P16010267229473925443.f1, A014940.P16010267229473925443.a, A014940.P5377746581735965324.a] [A001792, A001792.P8277491211121309808.a]

end A014940

/-! ## A014940.P5030405901833669742

`∑[(n+1)*A018039(3*n)]`
-/

namespace A014940.P5030405901833669742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A018039 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014940.P5030405901833669742

namespace A014940

/-- `∑[(n+1)*A018039(3*n)]` -/
def P5030405901833669742.Spec : Prop :=
  ∀ n, P5030405901833669742.a n = A014940 (n + 1)

end A014940

/-!
# A014941: a(1)=1, a(n) = n*23^(n-1) + a(n-1).

The programs for A014941, the canonical program `A014941.P350359841862336919` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014941 has offset 1).

The definition of A014941 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*23^n+a(n-1)` (program `A014941.P350359841862336919`, by `A014941.P350359841862336919.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014941.P508939093202388398

`ogf(1/(1-47x+575x^2-529x^3))`
-/

namespace A014941.P508939093202388398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -47, 575, -529] n

end

end A014941.P508939093202388398

namespace A014941

/-- `ogf(1/(1-47x+575x^2-529x^3))` -/
def P508939093202388398.Spec : Prop :=
  ∀ n, P508939093202388398.a n = A014941 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P508939093202388398.correct : P508939093202388398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014941, Nat.add_sub_cancel, A014941.P508939093202388398.a, A014941.P350359841862336919.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014941

/-! ## A014941.P350359841862336919

`(n+1)*23^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014941

/-- `(n+1)*23^n+a(n-1)` -/
def P350359841862336919.Spec : Prop :=
  ∀ n, (P350359841862336919.a n : ℤ) = A014941 (n + 1)

theorem P350359841862336919.correct : P350359841862336919.Spec := by
  intro n
  simp only [A014941, Nat.add_sub_cancel]

end A014941

/-! ## A014941.P2121512982473722082

`46*a(n-1)-529*a(n-2)+1` with `a(0)=1, a(1)=47`
-/

namespace A014941.P2121512982473722082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 47] fun n a =>
  46 * a (n - 1) - 529 * a (n - 2) + 1

end

end A014941.P2121512982473722082

namespace A014941

/-- `46*a(n-1)-529*a(n-2)+1` -/
def P2121512982473722082.Spec : Prop :=
  ∀ n, P2121512982473722082.a n = A014941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2121512982473722082.correct : P2121512982473722082.Spec := by
  sequence_tactic Tactics.keepers_merged [A014941] [A014941.P2121512982473722082.a, A014941.P350359841862336919.a] []

end A014941

/-! ## A014941.P17123991577593681751

`(1+23^(n+1)*(22*(n+1)-1))/484`
-/

namespace A014941.P17123991577593681751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (23 ^ (n + 1) : ℤ) * ((22 * (n + 1) : ℤ) - 1) : ℚ) / 484

end

end A014941.P17123991577593681751

namespace A014941

/-- `(1+23^(n+1)*(22*(n+1)-1))/484` -/
def P17123991577593681751.Spec : Prop :=
  ∀ n, P17123991577593681751.a n = (A014941 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17123991577593681751.correct : P17123991577593681751.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014941, Nat.add_sub_cancel, A014941.P17123991577593681751.a, A014941.P350359841862336919.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014941, Nat.add_sub_cancel, A014941.P17123991577593681751.a, A014941.P350359841862336919.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014941

/-! ## A014941.P526532523785847304

`∑[23*a(n-1)]+23*a(n-1)` with `a(0)=1`
-/

namespace A014941.P526532523785847304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  23 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 23 * a (n - 1)

end

end A014941.P526532523785847304

namespace A014941

/-- `∑[23*a(n-1)]+23*a(n-1)` -/
def P526532523785847304.Spec : Prop :=
  ∀ n, (P526532523785847304.a n : ℤ) = A014941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P526532523785847304.correct : P526532523785847304.Spec := by
  sequence_tactic Tactics.keepers_merged [A014941] [A014941.P526532523785847304.f1, A014941.P526532523785847304.a, A014941.P350359841862336919.a] []

end A014941

/-! ## A014941.P9277649812796387018

`∑[(n+1)*A009967(n)]`
-/

namespace A014941.P9277649812796387018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A009967 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014941.P9277649812796387018

namespace A014941

/-- `∑[(n+1)*A009967(n)]` -/
def P9277649812796387018.Spec : Prop :=
  ∀ n, P9277649812796387018.a n = A014941 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9277649812796387018.correct : P9277649812796387018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014941] [A014941.P9277649812796387018.f1, A014941.P9277649812796387018.a, A014941.P350359841862336919.a] [A009967, A009967.P16923268497434393121.a]

end A014941

/-! ## A014941.P4950154695619576730

`∑[(n+1)*A018042(3*n)]`
-/

namespace A014941.P4950154695619576730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A018042 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014941.P4950154695619576730

namespace A014941

/-- `∑[(n+1)*A018042(3*n)]` -/
def P4950154695619576730.Spec : Prop :=
  ∀ n, P4950154695619576730.a n = A014941 (n + 1)

end A014941

/-!
# A014942: a(n) = (1 + 24^n*(23*n - 1))/529.

The programs for A014942, the canonical program `A014942.P419489120059905238` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014942 has offset 1).

The definition of A014942 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+24^(n+1)*(23*(n+1)-1))/529` (program `A014942.P4609355748588416806`, by `A014942.P4609355748588416806.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014942.P7773424331913981417

`ogf(1/(1-49x+624x^2-576x^3))`
-/

namespace A014942.P7773424331913981417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -49, 624, -576] n

end

end A014942.P7773424331913981417

namespace A014942

/-- `ogf(1/(1-49x+624x^2-576x^3))` -/
def P7773424331913981417.Spec : Prop :=
  ∀ n, P7773424331913981417.a n = A014942 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7773424331913981417.correct : P7773424331913981417.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014942, Nat.add_sub_cancel, A014942.P7773424331913981417.a, A014942.P419489120059905238.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014942

/-! ## A014942.P3006405348292066357

`a(n-1)+(n+1)*24^n` with `a(0)=1`
-/

namespace A014942.P3006405348292066357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1) * 24 ^ n

end

end A014942.P3006405348292066357

namespace A014942

/-- `a(n-1)+(n+1)*24^n` -/
def P3006405348292066357.Spec : Prop :=
  ∀ n, (P3006405348292066357.a n : ℤ) = A014942 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3006405348292066357.correct : P3006405348292066357.Spec := by
  sequence_tactic Tactics.keepers_merged [A014942] [A014942.P3006405348292066357.a, A014942.P419489120059905238.a] []

end A014942

/-! ## A014942.P419489120059905238

`48*a(n-1)-576*a(n-2)+1` with `a(0)=1, a(1)=49`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014942

/-- `48*a(n-1)-576*a(n-2)+1` -/
def P419489120059905238.Spec : Prop :=
  ∀ n, P419489120059905238.a n = A014942 (n + 1)

theorem P419489120059905238.correct : P419489120059905238.Spec := by
  intro n
  simp only [A014942, Nat.add_sub_cancel]

end A014942

/-! ## A014942.P4609355748588416806

`(1+24^(n+1)*(23*(n+1)-1))/529`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A014942.P4609355748588416806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (24 ^ (n + 1) : ℤ) * ((23 * (n + 1) : ℤ) - 1) : ℚ) / 529

end

end A014942.P4609355748588416806

namespace A014942

/-- `(1+24^(n+1)*(23*(n+1)-1))/529` -/
def P4609355748588416806.Spec : Prop :=
  ∀ n, P4609355748588416806.a n = (A014942 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4609355748588416806.correct : P4609355748588416806.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A014942, Nat.add_sub_cancel, A014942.P4609355748588416806.a, A014942.P419489120059905238.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A014942, Nat.add_sub_cancel, A014942.P4609355748588416806.a, A014942.P419489120059905238.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014942

/-! ## A014942.P4609670925070359347

`∑[24*a(n-1)]+24*a(n-1)` with `a(0)=1`
-/

namespace A014942.P4609670925070359347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  24 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 24 * a (n - 1)

end

end A014942.P4609670925070359347

namespace A014942

/-- `∑[24*a(n-1)]+24*a(n-1)` -/
def P4609670925070359347.Spec : Prop :=
  ∀ n, (P4609670925070359347.a n : ℤ) = A014942 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4609670925070359347.correct : P4609670925070359347.Spec := by
  sequence_tactic Tactics.keepers_merged [A014942] [A014942.P4609670925070359347.f1, A014942.P4609670925070359347.a, A014942.P419489120059905238.a] []

end A014942

/-! ## A014942.P16796033869125445535

`∑[(n+1)*A009968(n)]`
-/

namespace A014942.P16796033869125445535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A009968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014942.P16796033869125445535

namespace A014942

/-- `∑[(n+1)*A009968(n)]` -/
def P16796033869125445535.Spec : Prop :=
  ∀ n, P16796033869125445535.a n = A014942 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16796033869125445535.correct : P16796033869125445535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014942] [A014942.P16796033869125445535.f1, A014942.P16796033869125445535.a, A014942.P419489120059905238.a] [A009968, A009968.P13303915653291488908.a]

end A014942

/-!
# A014943: a(1)=1, a(n) = n*25^(n-1) + a(n-1).

The programs for A014943, the canonical program `A014943.P1442789012947507868` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014943 has offset 1).

The definition of A014943 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*25^n+a(n-1)` (program `A014943.P1442789012947507868`, by `A014943.P1442789012947507868.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014943.P12969715128252596295

`ogf(1/(1-51x+675x^2-625x^3))`
-/

namespace A014943.P12969715128252596295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -51, 675, -625] n

end

end A014943.P12969715128252596295

namespace A014943

/-- `ogf(1/(1-51x+675x^2-625x^3))` -/
def P12969715128252596295.Spec : Prop :=
  ∀ n, P12969715128252596295.a n = A014943 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12969715128252596295.correct : P12969715128252596295.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014943, Nat.add_sub_cancel, A014943.P12969715128252596295.a, A014943.P1442789012947507868.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014943

/-! ## A014943.P1442789012947507868

`(n+1)*25^n+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014943

/-- `(n+1)*25^n+a(n-1)` -/
def P1442789012947507868.Spec : Prop :=
  ∀ n, (P1442789012947507868.a n : ℤ) = A014943 (n + 1)

theorem P1442789012947507868.correct : P1442789012947507868.Spec := by
  intro n
  simp only [A014943, Nat.add_sub_cancel]

end A014943

/-! ## A014943.P5307681781976705817

`50*a(n-1)-625*a(n-2)+1` with `a(0)=1, a(1)=51`
-/

namespace A014943.P5307681781976705817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 51] fun n a =>
  50 * a (n - 1) - 625 * a (n - 2) + 1

end

end A014943.P5307681781976705817

namespace A014943

/-- `50*a(n-1)-625*a(n-2)+1` -/
def P5307681781976705817.Spec : Prop :=
  ∀ n, P5307681781976705817.a n = A014943 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5307681781976705817.correct : P5307681781976705817.Spec := by
  sequence_tactic Tactics.keepers_merged [A014943] [A014943.P5307681781976705817.a, A014943.P1442789012947507868.a] []

end A014943

/-! ## A014943.P2049363957795728339

`∑[(1+n)*25^n]`
-/

namespace A014943.P2049363957795728339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * 25 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014943.P2049363957795728339

namespace A014943

/-- `∑[(1+n)*25^n]` -/
def P2049363957795728339.Spec : Prop :=
  ∀ n, (P2049363957795728339.a n : ℤ) = A014943 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2049363957795728339.correct : P2049363957795728339.Spec := by
  sequence_tactic Tactics.keepers_merged [A014943] [A014943.P2049363957795728339.f1, A014943.P2049363957795728339.a, A014943.P1442789012947507868.a] []

end A014943

/-! ## A014943.P2204206141658769066

`∑[(n+1)*∑[5*a(n-1)]²]` with `a(0)=1, a(1)=4`
-/

namespace A014943.P2204206141658769066
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  5 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014943.P2204206141658769066

namespace A014943

/-- `∑[(n+1)*∑[5*a(n-1)]²]` -/
def P2204206141658769066.Spec : Prop :=
  ∀ n, (P2204206141658769066.a n : ℤ) = A014943 (n + 1)

end A014943

/-! ## A014943.P9620003140597844442

`∑[25*a(n-1)]+25*a(n-1)` with `a(0)=1`
-/

namespace A014943.P9620003140597844442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  25 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 25 * a (n - 1)

end

end A014943.P9620003140597844442

namespace A014943

/-- `∑[25*a(n-1)]+25*a(n-1)` -/
def P9620003140597844442.Spec : Prop :=
  ∀ n, (P9620003140597844442.a n : ℤ) = A014943 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9620003140597844442.correct : P9620003140597844442.Spec := by
  sequence_tactic Tactics.keepers_merged [A014943] [A014943.P9620003140597844442.f1, A014943.P9620003140597844442.a, A014943.P1442789012947507868.a] []

end A014943

/-! ## A014943.P17769173584404215167

`∑[A159727(2*(n+1))]/8`
-/

namespace A014943.P17769173584404215167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159727 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 8

end

end A014943.P17769173584404215167

namespace A014943

/-- `∑[A159727(2*(n+1))]/8` -/
def P17769173584404215167.Spec : Prop :=
  ∀ n, P17769173584404215167.a n = (A014943 (n + 1) : ℚ)

end A014943

/-! ## A014943.P8589865798414237175

`∑[A053464(2*(n+1))]/10`
-/

namespace A014943.P8589865798414237175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053464 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 10

end

end A014943.P8589865798414237175

namespace A014943

/-- `∑[A053464(2*(n+1))]/10` -/
def P8589865798414237175.Spec : Prop :=
  ∀ n, P8589865798414237175.a n = (A014943 (n + 1) : ℚ)

end A014943

/-!
# A014944: Inverse of 935th cyclotomic polynomial.

The programs for A014944, there is no canonical definition to state claims against.
-/

/-! ## A014944.P2025269411753056044

`A015879(n)*A033999(n)`
-/

namespace A014944.P2025269411753056044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015879 n * A033999 n

end

end A014944.P2025269411753056044

/-! ## A014944.P15341639976582288046

`Δ[A060838(A134083(n)²)]`
-/

namespace A014944.P15341639976582288046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060838 (A134083 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014944.P15341639976582288046

/-! ## A014944.P13513468625725100640

`Δ[char[A030104(A069784(n+5))]]`
-/

namespace A014944.P13513468625725100640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030104 (A069784 (n + 5)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A014944.P13513468625725100640

/-! ## A014944.P10120190760326193618

`A015054(lt[A228114(n+1), A008478(n+1)])`
-/

namespace A014944.P10120190760326193618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015054 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014944.P10120190760326193618

/-! ## A014944.P16300299533622541559

`A016339(A024632(n))`
-/

namespace A014944.P16300299533622541559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 (A024632 n).toNat

end

end A014944.P16300299533622541559

/-!
# A014945: Numbers k such that k divides 4^k - 1.

The programs for A014945, there is no canonical definition to state claims against.
-/

/-! ## A014945.P45891457582854615

`A014741(n+2)/2`
-/

namespace A014945.P45891457582854615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014741 (n + 2) : ℚ) / 2

end

end A014945.P45891457582854615

/-! ## A014945.P12847094075269126006

`a(n-1)*ratio[A014741(n+1)]` with `a(0)=1`
-/

namespace A014945.P12847094075269126006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014741 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A014945.P12847094075269126006

/-! ## A014945.P9692209147208527517

`record[A014741(A028310(n))/A040000(n)]`
-/

namespace A014945.P9692209147208527517
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014741 (A028310 n).toNat : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014945.P9692209147208527517

/-! ## A014945.P6481707363837731817

`record[A014741(A008619(n))/A040000(n)]`
-/

namespace A014945.P6481707363837731817
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014741 (A008619 n).toNat : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014945.P6481707363837731817

/-! ## A014945.P17412902130334537356

`record[A014741(A065033(n))/A040000(n)]`
-/

namespace A014945.P17412902130334537356
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014741 (A065033 n).toNat : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014945.P17412902130334537356

/-! ## A014945.P16552323595989848170

`∑[A273943(Δ[A014741(n+1)])]`
-/

namespace A014945.P16552323595989848170
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014741 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014945.P16552323595989848170

/-! ## A014945.P8445794666134702722

`∑[A302042(Δ[A014741(n+1)])]`
-/

namespace A014945.P8445794666134702722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014741 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014945.P8445794666134702722

/-! ## A014945.P5243068399107255941

`∩[A014851(n+1), A125227(n+3)]`
-/

namespace A014945.P5243068399107255941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014945.P5243068399107255941

/-! ## A014945.P16331065115894831524

`∩[A014851(n+1), A014957(n+1)]`
-/

namespace A014945.P16331065115894831524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014945.P16331065115894831524

/-! ## A014945.P944827359027405258

`∩[A014957(n+1), A125227(n+3)]`
-/

namespace A014945.P944827359027405258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014945.P944827359027405258

/-! ## A014945.P17444503928380118350

`∑[A302032(Δ[A014741(n+1)])]`
-/

namespace A014945.P17444503928380118350
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014741 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302032 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014945.P17444503928380118350

/-! ## A014945.P10584574564693821091

`∩[A014866(n+1), A125227(n+3)]`
-/

namespace A014945.P10584574564693821091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014866 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014945.P10584574564693821091

/-! ## A014945.P6751056279855330961

`∩[A014851(n+1), A251535(n)]`
-/

namespace A014945.P6751056279855330961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251535 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014945.P6751056279855330961

/-! ## A014945.P5380991741581874645

`∑[A038572(Δ[A014741(n+1)])]`
-/

namespace A014945.P5380991741581874645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014741 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014945.P5380991741581874645

/-! ## A014945.P10257858528940942421

`∑[A185048(Δ[A014741(n+1)])]`
-/

namespace A014945.P10257858528940942421
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014741 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185048 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014945.P10257858528940942421

/-!
# A014946: Numbers k that divide 6^k-1.

The programs for A014946, there is no canonical definition to state claims against.
-/

/-! ## A014946.P16677278162557620946

`A333432(A052905(n+3))`
-/

namespace A014946.P16677278162557620946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333432 (A052905 (n + 3)).toNat

end

end A014946.P16677278162557620946

/-! ## A014946.P10241694783426883888

`record[or(1, A333432(A052905(n)))]`
-/

namespace A014946.P10241694783426883888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A333432 (A052905 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014946.P10241694783426883888

/-! ## A014946.P4837974305059727645

`∩[A014853(n+1), A218394(n+1)]`
-/

namespace A014946.P4837974305059727645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014946.P4837974305059727645

/-! ## A014946.P2706785726108260564

`filter[A014853(n+1), A187074(#)]`
-/

namespace A014946.P2706785726108260564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014853 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A014946.P2706785726108260564

/-! ## A014946.P5463301506809991245

`filter[A014853(n+1), A372574(#)]`
-/

namespace A014946.P5463301506809991245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014853 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A372574 (f1 j).toNat = 1) n)

end

end A014946.P5463301506809991245

/-!
# A014947: Inverse of 938th cyclotomic polynomial.

The programs for A014947, there is no canonical definition to state claims against.
-/

/-! ## A014947.P2441680912611064089

`A015885(2*n)`
-/

namespace A014947.P2441680912611064089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015885 (2 * n)

end

end A014947.P2441680912611064089

/-! ## A014947.P7131307378679277810

`(-1)^n*A014478(n)`
-/

namespace A014947.P7131307378679277810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A014478 n

end

end A014947.P7131307378679277810

/-! ## A014947.P1946358144771111538

`A015003(lt[A127323(n), A262941(2*n+3)])`
-/

namespace A014947.P1946358144771111538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127323 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262941 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015003 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014947.P1946358144771111538

/-!
# A014948: Numbers k such that k divides s(k), where s(1)=1, s(j)= s(j-1) + j*7^(j-1).

The programs for A014948, there is no canonical definition to state claims against.
-/

/-! ## A014948.P2900950950882697991

`∩[A014854(n+1), A067947(n+1)]`
-/

namespace A014948.P2900950950882697991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014854 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014948.P2900950950882697991

/-! ## A014948.P9833218110512843564

`∩[2*n+1, A067947(n+1)]`
-/

namespace A014948.P9833218110512843564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014948.P9833218110512843564

/-! ## A014948.P17535020397045286433

`record[A000265(A067947(n+1))]`
-/

namespace A014948.P17535020397045286433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A067947 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014948.P17535020397045286433

/-! ## A014948.P16530551801473722754

`filter[A067947(n+1), A374134(#)]`
-/

namespace A014948.P16530551801473722754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A014948.P16530551801473722754

/-! ## A014948.P7682036275275669385

`filter[A067947(n+1), A356172(#)]`
-/

namespace A014948.P7682036275275669385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356172 (f1 j).toNat = 1) n)

end

end A014948.P7682036275275669385

/-!
# A014949: Numbers k that divide 8^k - 1.

The programs for A014949, there is no canonical definition to state claims against.
-/

/-! ## A014949.P15733322467717065175

`A333432(eq[7, A193592(n)])`
-/

namespace A014949.P15733322467717065175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333432 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014949.P15733322467717065175

/-! ## A014949.P2144106764689319468

`∩[A014855(n+1), A125227(n+3)]`
-/

namespace A014949.P2144106764689319468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014949.P2144106764689319468

/-! ## A014949.P8415044557997202129

`∩[A014855(n+1), A036259(n+1)]`
-/

namespace A014949.P8415044557997202129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014949.P8415044557997202129

/-! ## A014949.P2693974960401363087

`∩[A014855(n+1), A058529(n+1)]`
-/

namespace A014949.P2693974960401363087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014949.P2693974960401363087

/-! ## A014949.P12098042790967858427

`∩[A014855(n+1), A253408(n+1)]`
-/

namespace A014949.P12098042790967858427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253408 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014949.P12098042790967858427

/-!
# A014950: Numbers m such that m divides 10^m - 1.

The programs for A014950, there is no canonical definition to state claims against.
-/

/-! ## A014950.P15294927974710240392

`∩[A014822(n+1), A251535(n)]`
-/

namespace A014950.P15294927974710240392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251535 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014950.P15294927974710240392

/-! ## A014950.P7040045475105921420

`∩[A014822(n+1), A066207(n+1)]`
-/

namespace A014950.P7040045475105921420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014950.P7040045475105921420

/-! ## A014950.P4094678399658932646

`filter[A014822(n+1), A353816(#)]`
-/

namespace A014950.P4094678399658932646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014822 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A014950.P4094678399658932646

/-! ## A014950.P9291904571914261883

`∩[A014822(n+1), A266836(n+1)]`
-/

namespace A014950.P9291904571914261883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014950.P9291904571914261883

/-! ## A014950.P13119694263377851707

`∩[A003136(n+1), A014822(n+1)]`
-/

namespace A014950.P13119694263377851707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014822 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014950.P13119694263377851707

/-!
# A014951: Positive integers k such that k divides 12^k - 1.

The programs for A014951, there is no canonical definition to state claims against.
-/

/-! ## A014951.P732995454346405129

`∩[A014859(n+1), A015958(n+1)]`
-/

namespace A014951.P732995454346405129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014951.P732995454346405129

/-! ## A014951.P12122610870158874215

`∩[A014859(n+1), A045595(n+1)]`
-/

namespace A014951.P12122610870158874215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014951.P12122610870158874215

/-! ## A014951.P8886531597274197428

`∩[A014859(n+1), A228440(n+1)]`
-/

namespace A014951.P8886531597274197428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228440 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014951.P8886531597274197428

/-! ## A014951.P2502870905135427097

`A333432(eq[11, A193592(n)])`
-/

namespace A014951.P2502870905135427097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333432 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014951.P2502870905135427097

/-! ## A014951.P17756868588619907048

`A228440(A106000(n+1))`
-/

namespace A014951.P17756868588619907048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228440 (A106000 (n + 1)).toNat

end

end A014951.P17756868588619907048

/-!
# A014952: Inverse of 943rd cyclotomic polynomial.

The programs for A014952, there is no canonical definition to state claims against.
-/

/-! ## A014952.P7184997439232123984

`A015895(n)*A033999(n)`
-/

namespace A014952.P7184997439232123984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015895 n * A033999 n

end

end A014952.P7184997439232123984

/-! ## A014952.P17256157227453666801

`A164555(A002098(ceil(sqrt(n+1)-(n+1)^(1/3))))`
-/

namespace A014952.P17256157227453666801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164555 (A002098 ⌈Real.sqrt (n + 1 : ℝ) - (n + 1 : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌉.toNat).toNat

end

end A014952.P17256157227453666801

/-! ## A014952.P5801250564703803532

`∑[floor(A340453(n)/(8*A151729(n)+1))]`
-/

namespace A014952.P5801250564703803532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A340453 n : ℚ) / (8 * A151729 n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014952.P5801250564703803532

/-! ## A014952.P2921782975830365910

`∑[floor(A340453(n)/(A359897(n)+1))]`
-/

namespace A014952.P2921782975830365910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A340453 n : ℚ) / (A359897 n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014952.P2921782975830365910

/-! ## A014952.P3378046752004695426

`A016192(round(sqrt(A334227(n)))+n+3)`
-/

namespace A014952.P3378046752004695426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016192 (SequenceMachineLib.roundAway (Real.sqrt (A334227 n : ℝ)) + (n + 3 : ℤ)).toNat

end

end A014952.P3378046752004695426

/-!
# A014953: Numbers k such that k divides s(k), where s(1)=1, s(j) = s(j-1) + j*13^(j-1).

The programs for A014953, there is no canonical definition to state claims against.
-/

/-! ## A014953.P7363407919172968586

`∩[A116621(n+1), A251535(n)]`
-/

namespace A014953.P7363407919172968586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116621 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251535 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014953.P7363407919172968586

/-! ## A014953.P13672813439797542320

`∩[A014861(n+1), A116621(n+1)]`
-/

namespace A014953.P13672813439797542320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014861 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116621 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014953.P13672813439797542320

/-! ## A014953.P2448121003891728679

`∩[2*n+1, A116621(n+1)]`
-/

namespace A014953.P2448121003891728679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116621 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014953.P2448121003891728679

/-! ## A014953.P3104078626908280911

`filter[A116621(n+1), A374134(#)]`
-/

namespace A014953.P3104078626908280911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A014953.P3104078626908280911

/-! ## A014953.P18109112841352543191

`filter[A116621(n+1), A374136(#)]`
-/

namespace A014953.P18109112841352543191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374136 (f1 j).toNat = 1) n)

end

end A014953.P18109112841352543191

/-!
# A014954: Inverse of 945th cyclotomic polynomial.

The programs for A014954, there is no canonical definition to state claims against.
-/

/-! ## A014954.P3103598422377774817

`A014324(gcd(n, record[n%or(3, n)]))`
-/

namespace A014954.P3103598422377774817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % Nat.lor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014324 (Nat.gcd n (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)))

end

end A014954.P3103598422377774817

/-! ## A014954.P3866269047940182695

`A010892(n)*A015899(n)`
-/

namespace A014954.P3866269047940182695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n * A015899 n

end

end A014954.P3866269047940182695

/-! ## A014954.P7184400984727840729

`A014027(n)*A015899(n)`
-/

namespace A014954.P7184400984727840729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014027 n * A015899 n

end

end A014954.P7184400984727840729

/-! ## A014954.P17033401219148505354

`A015899(n)*A033999(n)`
-/

namespace A014954.P17033401219148505354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A033999 n

end

end A014954.P17033401219148505354

/-! ## A014954.P4175585560884633405

`A015899(n)*A057079(n)`
-/

namespace A014954.P4175585560884633405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A057079 n

end

end A014954.P4175585560884633405

/-! ## A014954.P6870734531374829083

`A015899(n)*A081729(n)`
-/

namespace A014954.P6870734531374829083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A081729 n

end

end A014954.P6870734531374829083

/-! ## A014954.P12483022220111076446

`A015899(n)*A099916(n)`
-/

namespace A014954.P12483022220111076446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A099916 n

end

end A014954.P12483022220111076446

/-! ## A014954.P3822868581608145523

`A015899(n)*A101676(n)`
-/

namespace A014954.P3822868581608145523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A101676 n

end

end A014954.P3822868581608145523

/-! ## A014954.P12753188643904877743

`A015899(n)*A103368(n)`
-/

namespace A014954.P12753188643904877743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A103368 n

end

end A014954.P12753188643904877743

/-! ## A014954.P17290242235516805690

`A015899(n)*A117373(n)`
-/

namespace A014954.P17290242235516805690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A117373 n

end

end A014954.P17290242235516805690

/-! ## A014954.P7051928767549928509

`A015899(n)*A117378(n)`
-/

namespace A014954.P7051928767549928509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A117378 n

end

end A014954.P7051928767549928509

/-! ## A014954.P112104968105579820

`A015899(n)*A128213(n)`
-/

namespace A014954.P112104968105579820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A128213 n

end

end A014954.P112104968105579820

/-! ## A014954.P17325309262013308331

`A015899(n)*A130151(n)`
-/

namespace A014954.P17325309262013308331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A130151 n

end

end A014954.P17325309262013308331

/-! ## A014954.P5264047933289747236

`A015899(n)*A130806(n)`
-/

namespace A014954.P5264047933289747236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A130806 n

end

end A014954.P5264047933289747236

/-! ## A014954.P6657187030544706591

`A015899(n)*A130815(n)`
-/

namespace A014954.P6657187030544706591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A130815 n

end

end A014954.P6657187030544706591

/-! ## A014954.P8581188841705176125

`A015899(n)*A131017(n)`
-/

namespace A014954.P8581188841705176125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A131017 n

end

end A014954.P8581188841705176125

/-! ## A014954.P7211622613179159432

`A015899(n)*A131556(n)`
-/

namespace A014954.P7211622613179159432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 n * A131556 n

end

end A014954.P7211622613179159432

/-!
# A014955: Inverse of 946th cyclotomic polynomial.

The programs for A014955, there is no canonical definition to state claims against.
-/

/-! ## A014955.P14009357999948678684

`A015901(2*n)`
-/

namespace A014955.P14009357999948678684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015901 (2 * n)

end

end A014955.P14009357999948678684

/-! ## A014955.P2041840242523278602

`A014482(n)*A033999(n)`
-/

namespace A014955.P2041840242523278602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014482 n * A033999 n

end

end A014955.P2041840242523278602

/-! ## A014955.P13223899892777529191

`A015483(A370132(n+1))`
-/

namespace A014955.P13223899892777529191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015483 (A370132 (n + 1)).toNat

end

end A014955.P13223899892777529191

/-! ## A014955.P2200668839055239414

`A015043(A175427(n+1))`
-/

namespace A014955.P2200668839055239414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015043 (A175427 (n + 1)).toNat

end

end A014955.P2200668839055239414

/-! ## A014955.P16877574553969819045

`A015043(A048338(n))`
-/

namespace A014955.P16877574553969819045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015043 (A048338 n).toNat

end

end A014955.P16877574553969819045

/-!
# A014956: Positive integers k such that k divides 14^k - 1.

The programs for A014956, there is no canonical definition to state claims against.
-/

/-! ## A014956.P2217708499881084972

`A333432(eq[13, A193592(n)])`
-/

namespace A014956.P2217708499881084972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333432 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014956.P2217708499881084972

/-! ## A014956.P12057905428820016237

`∩[A014862(n+1), A017533(n)]`
-/

namespace A014956.P12057905428820016237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017533 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014956.P12057905428820016237

/-!
# A014957: Positive integers k that divide 16^k - 1.

The programs for A014957, the canonical program `A014957.P9072266665745834225` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014957 has offset 1).

The definition of A014957 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 810 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014957.P2474945886863666358

`∩[2*n+1, A014866(n+1)]`
-/

namespace A014957.P2474945886863666358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014866 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014957.P2474945886863666358

namespace A014957

/-- `∩[2*n+1, A014866(n+1)]` -/
def P2474945886863666358.Spec : Prop :=
  ∀ n, (P2474945886863666358.a n : ℤ) = A014957 (n + 1)

end A014957

/-! ## A014957.P9072266665745834225

`record[A000265(A014866(1+n))]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A014957

/-- `record[A000265(A014866(1+n))]` -/
def P9072266665745834225.Spec : Prop :=
  ∀ n, P9072266665745834225.a n = A014957 (n + 1)

theorem P9072266665745834225.correct : P9072266665745834225.Spec := by
  intro n
  simp only [A014957, Nat.add_sub_cancel]

end A014957

/-! ## A014957.P5753118518602106381

`record[A302044(A014851(1+n))]`
-/

namespace A014957.P5753118518602106381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (A014851 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014957.P5753118518602106381

namespace A014957

/-- `record[A302044(A014851(1+n))]` -/
def P5753118518602106381.Spec : Prop :=
  ∀ n, P5753118518602106381.a n = A014957 (n + 1)

end A014957

/-! ## A014957.P13963916881224419025

`record[A302044(2*A014866(n+1))]`
-/

namespace A014957.P13963916881224419025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (2 * A014866 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014957.P13963916881224419025

namespace A014957

/-- `record[A302044(2*A014866(n+1))]` -/
def P13963916881224419025.Spec : Prop :=
  ∀ n, P13963916881224419025.a n = A014957 (n + 1)

end A014957

/-! ## A014957.P3784182379281988378

`record[A302044(A014866(n+1)+A014866(n+1))]`
-/

namespace A014957.P3784182379281988378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (A014866 (n + 1) + A014866 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014957.P3784182379281988378

namespace A014957

/-- `record[A302044(A014866(n+1)+A014866(n+1))]` -/
def P3784182379281988378.Spec : Prop :=
  ∀ n, P3784182379281988378.a n = A014957 (n + 1)

end A014957

/-! ## A014957.P1535625294040975255

`∩[A014866(n+1), A204458(n+1)]`
-/

namespace A014957.P1535625294040975255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014866 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204458 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014957.P1535625294040975255

namespace A014957

/-- `∩[A014866(n+1), A204458(n+1)]` -/
def P1535625294040975255.Spec : Prop :=
  ∀ n, (P1535625294040975255.a n : ℤ) = A014957 (n + 1)

end A014957

/-! ## A014957.P6540401505270708090

`∩[A014866(n+1), A004273(n)]`
-/

namespace A014957.P6540401505270708090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014866 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014957.P6540401505270708090

namespace A014957

/-- `∩[A014866(n+1), A004273(n)]` -/
def P6540401505270708090.Spec : Prop :=
  ∀ n, (P6540401505270708090.a n : ℤ) = A014957 (n + 1)

end A014957

/-! ## A014957.P18288913620705270611

`∩[A014866(n+1), A060747(n)]`
-/

namespace A014957.P18288913620705270611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014866 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014957.P18288913620705270611

namespace A014957

/-- `∩[A014866(n+1), A060747(n)]` -/
def P18288913620705270611.Spec : Prop :=
  ∀ n, (P18288913620705270611.a n : ℤ) = A014957 (n + 1)

end A014957

/-! ## A014957.P12975428570009183907

`filter[A014866(n+1), A000035(#)]`
-/

namespace A014957.P12975428570009183907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014866 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A014957.P12975428570009183907

namespace A014957

/-- `filter[A014866(n+1), A000035(#)]` -/
def P12975428570009183907.Spec : Prop :=
  ∀ n, P12975428570009183907.a n = A014957 (n + 1)

end A014957

/-! ## A014957.P12198068741022245892

`record[A029579(A014866(n+1)%A067946(n+1))]`
-/

namespace A014957.P12198068741022245892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (Int.tmod (A014866 (n + 1)) (A067946 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014957.P12198068741022245892

namespace A014957

/-- `record[A029579(A014866(n+1)%A067946(n+1))]` -/
def P12198068741022245892.Spec : Prop :=
  ∀ n, P12198068741022245892.a n = A014957 (n + 1)

end A014957

/-!
# A014958: Inverse of 949th cyclotomic polynomial.

The programs for A014958, there is no canonical definition to state claims against.
-/

/-! ## A014958.P14868695983610426553

`A015907(n)*A033999(n)`
-/

namespace A014958.P14868695983610426553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015907 n * A033999 n

end

end A014958.P14868695983610426553

/-! ## A014958.P10955724538901644033

`A014971(n-2*floor(n/2))*A015907(n)`
-/

namespace A014958.P10955724538901644033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014971 ((n : ℤ) - 2 * ⌊(n : ℚ) / 2⌋).toNat * A015907 n

end

end A014958.P10955724538901644033

/-! ## A014958.P15311041061595978175

`A014680(A358062(n+1)+1)`
-/

namespace A014958.P15311041061595978175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014680 (A358062 (n + 1) + 1).toNat

end

end A014958.P15311041061595978175

/-! ## A014958.P9014466134552157800

`∑[(-char[A137576(A173619(2*n+3))])^n]`
-/

namespace A014958.P9014466134552157800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137576 (A173619 (2 * n + 3)).toNat

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014958.P9014466134552157800

/-! ## A014958.P9630654949497447766

`A008966(round(sqrt(n))!)`
-/

namespace A014958.P9630654949497447766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ))).toNat)

end

end A014958.P9630654949497447766

/-! ## A014958.P15158793912396870294

`A212793(floor(sqrt(n)+1/2)!)`
-/

namespace A014958.P15158793912396870294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212793 (Nat.factorial ⌊Real.sqrt (n : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋.toNat)

end

end A014958.P15158793912396870294

/-! ## A014958.P11657552983461890127

`A354923(floor(sqrt(n)+1/2)!)`
-/

namespace A014958.P11657552983461890127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354923 (Nat.factorial ⌊Real.sqrt (n : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋.toNat)

end

end A014958.P11657552983461890127

/-! ## A014958.P1307406510927379849

`A359820(floor(sqrt(n)+1/2)!)`
-/

namespace A014958.P1307406510927379849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359820 (Nat.factorial ⌊Real.sqrt (n : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋.toNat)

end

end A014958.P1307406510927379849

/-! ## A014958.P14938914882282584033

`A332602(∑{#}[floor((n-3)/5), #])`
-/

namespace A014958.P14938914882282584033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 3 : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332602 (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A014958.P14938914882282584033

/-! ## A014958.P2515396376297841230

`round(root(round(5/A156349(n+1)), 6))`
-/

namespace A014958.P2515396376297841230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway (5 / (A156349 (n + 1) : ℚ)) : ℝ) ^ (1 / (6 : ℝ)))

end

end A014958.P2515396376297841230

/-!
# A014959: Integers k such that k divides 22^k - 1.

The programs for A014959, there is no canonical definition to state claims against.
-/

/-! ## A014959.P13762000430254582578

`∩[A014873(n+1), A364614(n+1)]`
-/

namespace A014959.P13762000430254582578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014959.P13762000430254582578

/-! ## A014959.P18134707970987358366

`∩[A014873(n+1), A266836(n+1)]`
-/

namespace A014959.P18134707970987358366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014959.P18134707970987358366

/-! ## A014959.P8485761696457237498

`∩[A003136(n+1), A014873(n+1)]`
-/

namespace A014959.P8485761696457237498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014873 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014959.P8485761696457237498

/-! ## A014959.P3852076432260645236

`∩[A014873(n+1), A236208(n+1)]`
-/

namespace A014959.P3852076432260645236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014959.P3852076432260645236

/-! ## A014959.P387262663834271334

`∩[A014873(n+1), A204454(n+1)]`
-/

namespace A014959.P387262663834271334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204454 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014959.P387262663834271334

/-!
# A014960: Integers n such that n divides 24^n - 1.

The programs for A014960, there is no canonical definition to state claims against.
-/

/-! ## A014960.P7803686412524239761

`A057193(record[A112301(n+1)])`
-/

namespace A014960.P7803686412524239761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057193 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A014960.P7803686412524239761

/-! ## A014960.P2142334301204067033

`∩[A014875(n+1), A057193(n+1)]`
-/

namespace A014960.P2142334301204067033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014875 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014960.P2142334301204067033

/-! ## A014960.P18310939254363535969

`A166660(A014951(n+1))`
-/

namespace A014960.P18310939254363535969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166660 (A014951 (n + 1)).toNat

end

end A014960.P18310939254363535969

/-!
# A014961: Inverse of 952nd cyclotomic polynomial.

The programs for A014961, there is no canonical definition to state claims against.
-/

/-! ## A014961.P5684718828642434109

`A014485(n/gcd(2, n))`
-/

namespace A014961.P5684718828642434109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014485 (SequenceMachineLib.roundAway ((n : ℚ) / (Nat.gcd 2 n : ℚ))).toNat

end

end A014961.P5684718828642434109

/-!
# A014962: Odd numbers k that divide 25^k - 1.

The programs for A014962, the canonical program `A014962.P17732096782003241198` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014962 has offset 1).

The definition of A014962 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014962.P15843379182955315863

`filter[A014876(1+n), A011558(#)]`
-/

namespace A014962.P15843379182955315863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A014962.P15843379182955315863

namespace A014962

/-- `filter[A014876(1+n), A011558(#)]` -/
def P15843379182955315863.Spec : Prop :=
  ∀ n, P15843379182955315863.a n = A014962 (n + 1)

end A014962

/-! ## A014962.P17732096782003241198

`record[A000265(A067946(1+n))]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A014962

/-- `record[A000265(A067946(1+n))]` -/
def P17732096782003241198.Spec : Prop :=
  ∀ n, P17732096782003241198.a n = A014962 (n + 1)

theorem P17732096782003241198.correct : P17732096782003241198.Spec := by
  intro n
  simp only [A014962, Nat.add_sub_cancel]

end A014962

/-! ## A014962.P12259899992000546193

`record[A171435(A067946(n+1))]`
-/

namespace A014962.P12259899992000546193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A067946 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014962.P12259899992000546193

namespace A014962

/-- `record[A171435(A067946(n+1))]` -/
def P12259899992000546193.Spec : Prop :=
  ∀ n, P12259899992000546193.a n = A014962 (n + 1)

end A014962

/-! ## A014962.P14751393668492704161

`∩[A014876(n+1), A236208(n+1)]`
-/

namespace A014962.P14751393668492704161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014962.P14751393668492704161

namespace A014962

/-- `∩[A014876(n+1), A236208(n+1)]` -/
def P14751393668492704161.Spec : Prop :=
  ∀ n, (P14751393668492704161.a n : ℤ) = A014962 (n + 1)

end A014962

/-! ## A014962.P15740953677765460110

`∩[A014876(n+1), A045572(n+1)]`
-/

namespace A014962.P15740953677765460110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014962.P15740953677765460110

namespace A014962

/-- `∩[A014876(n+1), A045572(n+1)]` -/
def P15740953677765460110.Spec : Prop :=
  ∀ n, (P15740953677765460110.a n : ℤ) = A014962 (n + 1)

end A014962

/-! ## A014962.P6818304101259372289

`∩[A014876(n+1), A241662(n+1)]`
-/

namespace A014962.P6818304101259372289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014962.P6818304101259372289

namespace A014962

/-- `∩[A014876(n+1), A241662(n+1)]` -/
def P6818304101259372289.Spec : Prop :=
  ∀ n, (P6818304101259372289.a n : ℤ) = A014962 (n + 1)

end A014962

/-! ## A014962.P16274471862154539995

`∩[A014876(n+1), A236207(n+1)]`
-/

namespace A014962.P16274471862154539995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014962.P16274471862154539995

namespace A014962

/-- `∩[A014876(n+1), A236207(n+1)]` -/
def P16274471862154539995.Spec : Prop :=
  ∀ n, (P16274471862154539995.a n : ℤ) = A014962 (n + 1)

end A014962

/-! ## A014962.P7203045311815043752

`∩[A014876(n+1), A047201(n+1)]`
-/

namespace A014962.P7203045311815043752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014962.P7203045311815043752

namespace A014962

/-- `∩[A014876(n+1), A047201(n+1)]` -/
def P7203045311815043752.Spec : Prop :=
  ∀ n, (P7203045311815043752.a n : ℤ) = A014962 (n + 1)

end A014962

/-! ## A014962.P4755119205734608562

`∩[A014876(n+1), A335155(n+1)]`
-/

namespace A014962.P4755119205734608562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014962.P4755119205734608562

namespace A014962

/-- `∩[A014876(n+1), A335155(n+1)]` -/
def P4755119205734608562.Spec : Prop :=
  ∀ n, (P4755119205734608562.a n : ℤ) = A014962 (n + 1)

end A014962

/-! ## A014962.P17835472330124624727

`record[A106621(A014876(n+1))]`
-/

namespace A014962.P17835472330124624727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106621 (A014876 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014962.P17835472330124624727

namespace A014962

/-- `record[A106621(A014876(n+1))]` -/
def P17835472330124624727.Spec : Prop :=
  ∀ n, P17835472330124624727.a n = A014962 (n + 1)

end A014962

/-!
# A014963: Exponential of Mangoldt function M(n): a(n) = 1 unless n is a prime or prime power, in which case a(n) = that prime.

The programs for A014963, the canonical program `A014963.P5975177236000282614` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014963 has offset 1).

The definition of A014963 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166140, A166142, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A014963.P17615328258165918102

`(n+1)/A048671(n+1)`
-/

namespace A014963.P17615328258165918102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A048671 (n + 1) : ℚ)

end

end A014963.P17615328258165918102

namespace A014963

/-- `(n+1)/A048671(n+1)` -/
def P17615328258165918102.Spec : Prop :=
  ∀ n, P17615328258165918102.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P10625348857169402680

`A008578(1+A297109(n+1))`
-/

namespace A014963.P10625348857169402680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A297109 (n + 1)).toNat

end

end A014963.P10625348857169402680

namespace A014963

/-- `A008578(1+A297109(n+1))` -/
def P10625348857169402680.Spec : Prop :=
  ∀ n, P10625348857169402680.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P5975177236000282614

`A166140(n+1)/A166142(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A014963

/-- `A166140(n+1)/A166142(n+1)` -/
def P5975177236000282614.Spec : Prop :=
  ∀ n, P5975177236000282614.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P13908637084105398137

`A010055(n+1)*(A007947(n+1)-1)+1`
-/

namespace A014963.P13908637084105398137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (n + 1) * (A007947 (n + 1) - 1) + 1

end

end A014963.P13908637084105398137

namespace A014963

/-- `A010055(n+1)*(A007947(n+1)-1)+1` -/
def P13908637084105398137.Spec : Prop :=
  ∀ n, P13908637084105398137.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P3508735546720738750

`A003418(n+1)/A003418(n)`
-/

namespace A014963.P3508735546720738750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (n + 1) : ℚ) / (A003418 n : ℚ)

end

end A014963.P3508735546720738750

namespace A014963

/-- `A003418(n+1)/A003418(n)` -/
def P3508735546720738750.Spec : Prop :=
  ∀ n, P3508735546720738750.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P17168906850544384217

`ceil((n+1)*∏{p}[n+1, #/(n+1)])`
-/

namespace A014963.P17168906850544384217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 1 : ℚ))⌉

end

end A014963.P17168906850544384217

namespace A014963

/-- `ceil((n+1)*∏{p}[n+1, #/(n+1)])` -/
def P17168906850544384217.Spec : Prop :=
  ∀ n, P17168906850544384217.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P16228036839977053326

`ceil((n+1)/∏{p}[n+1, (n+1)/#])`
-/

namespace A014963.P16228036839977053326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (∏ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ))⌉

end

end A014963.P16228036839977053326

namespace A014963

/-- `ceil((n+1)/∏{p}[n+1, (n+1)/#])` -/
def P16228036839977053326.Spec : Prop :=
  ∀ n, P16228036839977053326.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P11055410764715951226

`∑{d}[n+1, A140254(#)]`
-/

namespace A014963.P11055410764715951226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A140254 d

end

end A014963.P11055410764715951226

namespace A014963

/-- `∑{d}[n+1, A140254(#)]` -/
def P11055410764715951226.Spec : Prop :=
  ∀ n, P11055410764715951226.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P18111701077274708595

`∏{d}[A020500(n+1), #]`
-/

namespace A014963.P18111701077274708595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020500 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A014963.P18111701077274708595

namespace A014963

/-- `∏{d}[A020500(n+1), #]` -/
def P18111701077274708595.Spec : Prop :=
  ∀ n, (P18111701077274708595.a n : ℤ) = A014963 (n + 1)

end A014963

/-! ## A014963.P14787215536082867450

`∏{d}[A120007(n+1), #]`
-/

namespace A014963.P14787215536082867450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120007 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A014963.P14787215536082867450

namespace A014963

/-- `∏{d}[A120007(n+1), #]` -/
def P14787215536082867450.Spec : Prop :=
  ∀ n, (P14787215536082867450.a n : ℤ) = A014963 (n + 1)

end A014963

/-! ## A014963.P4373885757525479924

`A014973(∏{p}[n+1, #])`
-/

namespace A014963.P4373885757525479924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014973 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A014963.P4373885757525479924

namespace A014963

/-- `A014973(∏{p}[n+1, #])` -/
def P4373885757525479924.Spec : Prop :=
  ∀ n, P4373885757525479924.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P15124006436497402859

`A089026(∏{p}[n+1, #])`
-/

namespace A014963.P15124006436497402859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A014963.P15124006436497402859

namespace A014963

/-- `A089026(∏{p}[n+1, #])` -/
def P15124006436497402859.Spec : Prop :=
  ∀ n, P15124006436497402859.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P15403139535444434560

`A100994(∏{p}[n+1, #])`
-/

namespace A014963.P15403139535444434560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100994 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A014963.P15403139535444434560

namespace A014963

/-- `A100994(∏{p}[n+1, #])` -/
def P15403139535444434560.Spec : Prop :=
  ∀ n, P15403139535444434560.a n = A014963 (n + 1)

end A014963

/-! ## A014963.P17084136964784398678

`A140580(n+1)/(n+1)`
-/

namespace A014963.P17084136964784398678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140580 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A014963.P17084136964784398678

namespace A014963

/-- `A140580(n+1)/(n+1)` -/
def P17084136964784398678.Spec : Prop :=
  ∀ n, P17084136964784398678.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P4547709359339575830

`gcd(n+1, A182936(n+1))`
-/

namespace A014963.P4547709359339575830
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A182936 (n + 1))

end

end A014963.P4547709359339575830

namespace A014963

/-- `gcd(n+1, A182936(n+1))` -/
def P4547709359339575830.Spec : Prop :=
  ∀ n, (P4547709359339575830.a n : ℤ) = A014963 (n + 1)

end A014963

/-! ## A014963.P2427726255532365896

`∏{p}[C(A053585(n+1), n), #]`
-/

namespace A014963.P2427726255532365896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A053585 (n + 1)).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), p

end

end A014963.P2427726255532365896

namespace A014963

/-- `∏{p}[C(A053585(n+1), n), #]` -/
def P2427726255532365896.Spec : Prop :=
  ∀ n, (P2427726255532365896.a n : ℤ) = A014963 (n + 1)

end A014963

/-! ## A014963.P10445510812999679669

`(n+1)²/A140651(n+1)`
-/

namespace A014963.P10445510812999679669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A140651 (n + 1) : ℚ)

end

end A014963.P10445510812999679669

namespace A014963

/-- `(n+1)²/A140651(n+1)` -/
def P10445510812999679669.Spec : Prop :=
  ∀ n, P10445510812999679669.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P11605418507947492055

`∏{d}[n+1, #^-A008683(#)]`
-/

namespace A014963.P11605418507947492055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (d : ℚ) ^ (-A008683 d : ℤ)

end

end A014963.P11605418507947492055

namespace A014963

/-- `∏{d}[n+1, #^-A008683(#)]` -/
def P11605418507947492055.Spec : Prop :=
  ∀ n, P11605418507947492055.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P5447643576693666750

`∏{d}[n+1, #^A008683((n+1)/#)]`
-/

namespace A014963.P5447643576693666750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (d : ℚ) ^ (A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℤ)

end

end A014963.P5447643576693666750

namespace A014963

/-- `∏{d}[n+1, #^A008683((n+1)/#)]` -/
def P5447643576693666750.Spec : Prop :=
  ∀ n, P5447643576693666750.a n = (A014963 (n + 1) : ℚ)

end A014963

/-! ## A014963.P16537883421512829311

`A028310(A020500(n+1))`
-/

namespace A014963.P16537883421512829311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A020500 (n + 1)).toNat

end

end A014963.P16537883421512829311

namespace A014963

/-- `A028310(A020500(n+1))` -/
def P16537883421512829311.Spec : Prop :=
  ∀ n, P16537883421512829311.a n = A014963 (n + 1)

end A014963

/-!
# A014964: a(n) = lcm(n, 2^(n-1)).

The programs for A014964, the canonical program `A014964.P7763063300614449993` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014964 has offset 1).

The definition of A014964 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `lcm(n+1, 2^n)` (program `A014964.P7763063300614449993`, by `A014964.P7763063300614449993.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014964.P7763063300614449993

`lcm(n+1, 2^n)`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014964

/-- `lcm(n+1, 2^n)` -/
def P7763063300614449993.Spec : Prop :=
  ∀ n, (P7763063300614449993.a n : ℤ) = A014964 (n + 1)

theorem P7763063300614449993.correct : P7763063300614449993.Spec := by
  intro n
  simp only [A014964, Nat.add_sub_cancel]

end A014964

/-! ## A014964.P13915903184042459717

`(n+1)*A084623(n+1)`
-/

namespace A014964.P13915903184042459717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A084623 (n + 1)

end

end A014964.P13915903184042459717

namespace A014964

/-- `(n+1)*A084623(n+1)` -/
def P13915903184042459717.Spec : Prop :=
  ∀ n, P13915903184042459717.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P6977419974869888708

`(n+1)*2^(n-val(n+1, 2))`
-/

namespace A014964.P6977419974869888708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ) : ℤ)

end

end A014964.P6977419974869888708

namespace A014964

/-- `(n+1)*2^(n-val(n+1, 2))` -/
def P6977419974869888708.Spec : Prop :=
  ∀ n, P6977419974869888708.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P4665212505305290610

`(n+1)/gcd(n+1, 256)*2^n`
-/

namespace A014964.P4665212505305290610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) 256 : ℚ) * (2 ^ n : ℚ)

end

end A014964.P4665212505305290610

namespace A014964

/-- `(n+1)/gcd(n+1, 256)*2^n` -/
def P4665212505305290610.Spec : Prop :=
  ∀ n, P4665212505305290610.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P7820693450407533733

`(n+1)/2^val(n+1, 2)*2^n`
-/

namespace A014964.P7820693450407533733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) * (2 ^ n : ℚ)

end

end A014964.P7820693450407533733

namespace A014964

/-- `(n+1)/2^val(n+1, 2)*2^n` -/
def P7820693450407533733.Spec : Prop :=
  ∀ n, P7820693450407533733.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P8612652472978819395

`(n+1)*2^-val(n+1, 2)*2^n`
-/

namespace A014964.P8612652472978819395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (2 : ℚ) ^ (-(SequenceMachineLib.valuation (n + 1) 2 : ℤ) : ℤ) * (2 ^ n : ℚ)

end

end A014964.P8612652472978819395

namespace A014964

/-- `(n+1)*2^-val(n+1, 2)*2^n` -/
def P8612652472978819395.Spec : Prop :=
  ∀ n, P8612652472978819395.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P89298423032844655

`2^n*A000265(n+1)`
-/

namespace A014964.P89298423032844655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000265 (n + 1)

end

end A014964.P89298423032844655

namespace A014964

/-- `2^n*A000265(n+1)` -/
def P89298423032844655.Spec : Prop :=
  ∀ n, P89298423032844655.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P5399965443688313327

`2^n*A276234(n+1)`
-/

namespace A014964.P5399965443688313327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A276234 (n + 1)

end

end A014964.P5399965443688313327

namespace A014964

/-- `2^n*A276234(n+1)` -/
def P5399965443688313327.Spec : Prop :=
  ∀ n, P5399965443688313327.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P8064580814269711559

`(n+1)/2*A075101(n+1)`
-/

namespace A014964.P8064580814269711559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A075101 (n + 1) : ℚ)

end

end A014964.P8064580814269711559

namespace A014964

/-- `(n+1)/2*A075101(n+1)` -/
def P8064580814269711559.Spec : Prop :=
  ∀ n, P8064580814269711559.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P3611150833923965673

`(n+1)*2^A093049(n+1)`
-/

namespace A014964.P3611150833923965673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (2 : ℚ) ^ (A093049 (n + 1) : ℤ)

end

end A014964.P3611150833923965673

namespace A014964

/-- `(n+1)*2^A093049(n+1)` -/
def P3611150833923965673.Spec : Prop :=
  ∀ n, P3611150833923965673.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P15421032739000064389

`(A153733(n)+1)*A000079(n)`
-/

namespace A014964.P15421032739000064389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A153733 n + 1) * A000079 n

end

end A014964.P15421032739000064389

namespace A014964

/-- `(A153733(n)+1)*A000079(n)` -/
def P15421032739000064389.Spec : Prop :=
  ∀ n, P15421032739000064389.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P114016984771612409

`A213173(n)*A259445(n+1)`
-/

namespace A014964.P114016984771612409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213173 n * A259445 (n + 1)

end

end A014964.P114016984771612409

namespace A014964

/-- `A213173(n)*A259445(n+1)` -/
def P114016984771612409.Spec : Prop :=
  ∀ n, P114016984771612409.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P13800870476801151207

`A016116(n)²*A259445(n+1)`
-/

namespace A014964.P13800870476801151207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n ^ 2 * A259445 (n + 1)

end

end A014964.P13800870476801151207

namespace A014964

/-- `A016116(n)²*A259445(n+1)` -/
def P13800870476801151207.Spec : Prop :=
  ∀ n, P13800870476801151207.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P11932535440098487359

`A000265(n+1)*A011782(n+1)`
-/

namespace A014964.P11932535440098487359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A011782 (n + 1)

end

end A014964.P11932535440098487359

namespace A014964

/-- `A000265(n+1)*A011782(n+1)` -/
def P11932535440098487359.Spec : Prop :=
  ∀ n, P11932535440098487359.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P11211548871804803746

`A000265(n+1)*A131577(n+1)`
-/

namespace A014964.P11211548871804803746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A131577 (n + 1)

end

end A014964.P11211548871804803746

namespace A014964

/-- `A000265(n+1)*A131577(n+1)` -/
def P11211548871804803746.Spec : Prop :=
  ∀ n, P11211548871804803746.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P16191356911438138843

`A001787(n+1)/A006519(n+1)`
-/

namespace A014964.P16191356911438138843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001787 (n + 1) : ℚ) / (A006519 (n + 1) : ℚ)

end

end A014964.P16191356911438138843

namespace A014964

/-- `A001787(n+1)/A006519(n+1)` -/
def P16191356911438138843.Spec : Prop :=
  ∀ n, P16191356911438138843.a n = (A014964 (n + 1) : ℚ)

end A014964

/-! ## A014964.P4829569787580430804

`A000265(n+1)*A166444(n+2)`
-/

namespace A014964.P4829569787580430804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A166444 (n + 2)

end

end A014964.P4829569787580430804

namespace A014964

/-- `A000265(n+1)*A166444(n+2)` -/
def P4829569787580430804.Spec : Prop :=
  ∀ n, P4829569787580430804.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P17300218513247515562

`A000265(n+1)*A016116(2*n)`
-/

namespace A014964.P17300218513247515562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A016116 (2 * n)

end

end A014964.P17300218513247515562

namespace A014964

/-- `A000265(n+1)*A016116(2*n)` -/
def P17300218513247515562.Spec : Prop :=
  ∀ n, P17300218513247515562.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P16215570097296109505

`A000265(n+1)*A017910(2*n)`
-/

namespace A014964.P16215570097296109505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A017910 (2 * n)

end

end A014964.P16215570097296109505

namespace A014964

/-- `A000265(n+1)*A017910(2*n)` -/
def P16215570097296109505.Spec : Prop :=
  ∀ n, P16215570097296109505.a n = A014964 (n + 1)

end A014964

/-! ## A014964.P13881884739303202662

`A000265(n+1)*A017911(2*n)`
-/

namespace A014964.P13881884739303202662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A017911 (2 * n)

end

end A014964.P13881884739303202662

namespace A014964

/-- `A000265(n+1)*A017911(2*n)` -/
def P13881884739303202662.Spec : Prop :=
  ∀ n, P13881884739303202662.a n = A014964 (n + 1)

end A014964

/-!
# A014965: a(n) = lcm(n, Fibonacci(n)).

The programs for A014965, the canonical program `A014965.P11839716759523407531` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014965 has offset 1).

The definition of A014965 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `lcm(n+1, A000045(n+1))` (program `A014965.P11839716759523407531`, by `A014965.P11839716759523407531.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014965.P11839716759523407531

`lcm(n+1, A000045(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014965

/-- `lcm(n+1, A000045(n+1))` -/
def P11839716759523407531.Spec : Prop :=
  ∀ n, (P11839716759523407531.a n : ℤ) = A014965 (n + 1)

theorem P11839716759523407531.correct : P11839716759523407531.Spec := by
  intro n
  simp only [A014965, Nat.add_sub_cancel]

end A014965

/-! ## A014965.P4421853442212206421

`lcm(1+n, ∑[A212804(n)])`
-/

namespace A014965.P4421853442212206421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 + n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014965.P4421853442212206421

namespace A014965

/-- `lcm(1+n, ∑[A212804(n)])` -/
def P4421853442212206421.Spec : Prop :=
  ∀ n, (P4421853442212206421.a n : ℤ) = A014965 (n + 1)

end A014965

/-! ## A014965.P17767145360282505485

`(1+n)*A270312(n+1)`
-/

namespace A014965.P17767145360282505485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A270312 (n + 1)

end

end A014965.P17767145360282505485

namespace A014965

/-- `(1+n)*A270312(n+1)` -/
def P17767145360282505485.Spec : Prop :=
  ∀ n, P17767145360282505485.a n = A014965 (n + 1)

end A014965

/-! ## A014965.P12001658447029218261

`∑[-Δ[-lcm(n, A000045(n))]]`
-/

namespace A014965.P12001658447029218261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Int.lcm (n : ℤ) (A000045 n) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014965.P12001658447029218261

namespace A014965

/-- `∑[-Δ[-lcm(n, A000045(n))]]` -/
def P12001658447029218261.Spec : Prop :=
  ∀ n, P12001658447029218261.a n = A014965 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12001658447029218261.correct : P12001658447029218261.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014965] [A014965.P12001658447029218261.f2, A014965.P12001658447029218261.f1, A014965.P12001658447029218261.a, A014965.P11839716759523407531.a] []

end A014965

/-! ## A014965.P6535292416784095541

`lcm(n-1-2*n, Δ[A000045(2*n-(n-2))])`
-/

namespace A014965.P6535292416784095541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((2 * n : ℤ) - ((n : ℤ) - 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1 - (2 * n : ℤ)) (f1 (n + 1) - f1 n)

end

end A014965.P6535292416784095541

namespace A014965

/-- `lcm(n-1-2*n, Δ[A000045(2*n-(n-2))])` -/
def P6535292416784095541.Spec : Prop :=
  ∀ n, (P6535292416784095541.a n : ℤ) = A014965 (n + 1)

end A014965

/-! ## A014965.P10945101632084377939

`A000045(n+1)*A270313(n+1)`
-/

namespace A014965.P10945101632084377939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * A270313 (n + 1)

end

end A014965.P10945101632084377939

namespace A014965

/-- `A000045(n+1)*A270313(n+1)` -/
def P10945101632084377939.Spec : Prop :=
  ∀ n, P10945101632084377939.a n = A014965 (n + 1)

end A014965

/-! ## A014965.P16374206767276389873

`A212804(n+2)*A270313(n+1)`
-/

namespace A014965.P16374206767276389873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) * A270313 (n + 1)

end

end A014965.P16374206767276389873

namespace A014965

/-- `A212804(n+2)*A270313(n+1)` -/
def P16374206767276389873.Spec : Prop :=
  ∀ n, P16374206767276389873.a n = A014965 (n + 1)

end A014965

/-! ## A014965.P2301650041721275727

`A270313(n+1)*A324969(n+2)`
-/

namespace A014965.P2301650041721275727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270313 (n + 1) * A324969 (n + 2)

end

end A014965.P2301650041721275727

namespace A014965

/-- `A270313(n+1)*A324969(n+2)` -/
def P2301650041721275727.Spec : Prop :=
  ∀ n, P2301650041721275727.a n = A014965 (n + 1)

end A014965

/-! ## A014965.P7858253009804766360

`lcm(Δ[A001611(n+2)], A000027(n+1))`
-/

namespace A014965.P7858253009804766360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A000027 (n + 1))

end

end A014965.P7858253009804766360

namespace A014965

/-- `lcm(Δ[A001611(n+2)], A000027(n+1))` -/
def P7858253009804766360.Spec : Prop :=
  ∀ n, (P7858253009804766360.a n : ℤ) = A014965 (n + 1)

end A014965

/-! ## A014965.P1432177231991687741

`lcm(A000045(A266285(2*n)), A266285(2*n))`
-/

namespace A014965.P1432177231991687741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000045 (A266285 (2 * n)).toNat) (A266285 (2 * n))

end

end A014965.P1432177231991687741

namespace A014965

/-- `lcm(A000045(A266285(2*n)), A266285(2*n))` -/
def P1432177231991687741.Spec : Prop :=
  ∀ n, (P1432177231991687741.a n : ℤ) = A014965 (n + 1)

end A014965

/-! ## A014965.P12714443660557204033

`A045925(n+1)/A104714(n+1)`
-/

namespace A014965.P12714443660557204033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045925 (n + 1) : ℚ) / (A104714 (n + 1) : ℚ)

end

end A014965.P12714443660557204033

namespace A014965

/-- `A045925(n+1)/A104714(n+1)` -/
def P12714443660557204033.Spec : Prop :=
  ∀ n, P12714443660557204033.a n = (A014965 (n + 1) : ℚ)

end A014965

/-! ## A014965.P3669624068385100551

`(A014286(n+1)-A014286(n))/A104714(n+1)`
-/

namespace A014965.P3669624068385100551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014286 (n + 1) - A014286 n : ℚ) / (A104714 (n + 1) : ℚ)

end

end A014965.P3669624068385100551

namespace A014965

/-- `(A014286(n+1)-A014286(n))/A104714(n+1)` -/
def P3669624068385100551.Spec : Prop :=
  ∀ n, P3669624068385100551.a n = (A014965 (n + 1) : ℚ)

end A014965

/-! ## A014965.P6113703893198539445

`A259547(n+1)/(A000578(n+1)*A104714(n+1))`
-/

namespace A014965.P6113703893198539445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259547 (n + 1) : ℚ) / (A000578 (n + 1) * A104714 (n + 1) : ℚ)

end

end A014965.P6113703893198539445

namespace A014965

/-- `A259547(n+1)/(A000578(n+1)*A104714(n+1))` -/
def P6113703893198539445.Spec : Prop :=
  ∀ n, P6113703893198539445.a n = (A014965 (n + 1) : ℚ)

end A014965

/-!
# A014966: Inverse of 957th cyclotomic polynomial.

The programs for A014966, there is no canonical definition to state claims against.
-/

/-! ## A014966.P3439861235282067155

`A015923(n)*A033999(n)`
-/

namespace A014966.P3439861235282067155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015923 n * A033999 n

end

end A014966.P3439861235282067155

/-! ## A014966.P11897487347365708973

`A015428(A272269(n+1))`
-/

namespace A014966.P11897487347365708973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015428 (A272269 (n + 1)).toNat

end

end A014966.P11897487347365708973

/-!
# A014968: Expansion of (1/theta_4 - 1)/2.

The programs for A014968, there is no canonical definition to state claims against.
-/

/-! ## A014968.P7227896420344065809

`floor(∑[A211971(n)/2])`
-/

namespace A014968.P7227896420344065809
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211971 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A014968.P7227896420344065809

/-! ## A014968.P9909320223870515235

`floor(A015128(n)/2)`
-/

namespace A014968.P9909320223870515235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A015128 n : ℚ) / 2⌋

end

end A014968.P9909320223870515235

/-! ## A014968.P8285437630335383358

`∑{d}[n, A300274(#)/2]`
-/

namespace A014968.P8285437630335383358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A300274 d : ℚ) / 2

end

end A014968.P8285437630335383358

/-! ## A014968.P8598290475858675152

`round((abs(A004402(n))-1)/2)`
-/

namespace A014968.P8598290475858675152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((|A004402 n| - 1 : ℚ) / 2)

end

end A014968.P8598290475858675152

/-! ## A014968.P13442198031399279585

`(A015128(n)-A000007(n))/2`
-/

namespace A014968.P13442198031399279585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015128 n - A000007 n : ℚ) / 2

end

end A014968.P13442198031399279585

/-! ## A014968.P3057184867581211867

`n/A004277(n)*A015128(n)`
-/

namespace A014968.P3057184867581211867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A004277 n : ℚ) * (A015128 n : ℚ)

end

end A014968.P3057184867581211867

/-! ## A014968.P14296482023378580464

`A015128(n)-A015128(n)/A040000(n)`
-/

namespace A014968.P14296482023378580464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015128 n : ℚ) - (A015128 n : ℚ) / (A040000 n : ℚ)

end

end A014968.P14296482023378580464

/-! ## A014968.P2858535237996347599

`A015128(n)%A264685(n)/2`
-/

namespace A014968.P2858535237996347599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A015128 n) (A264685 n) : ℚ) / 2

end

end A014968.P2858535237996347599

/-! ## A014968.P7383378279372111719

`floor(A321884(A000096(n+1)+n+1)/2)`
-/

namespace A014968.P7383378279372111719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A321884 (A000096 (n + 1) + (n + 1 : ℤ)).toNat : ℚ) / 2⌋

end

end A014968.P7383378279372111719

/-! ## A014968.P16876706984531947365

`A015128(n)-A015128(n)/A000122(n²)`
-/

namespace A014968.P16876706984531947365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015128 n : ℚ) - (A015128 n : ℚ) / (A000122 (n ^ 2) : ℚ)

end

end A014968.P16876706984531947365

/-!
# A014969: Expansion of (theta_3(q) / theta_4(q))^2 in powers of q.

The programs for A014969, there is no canonical definition to state claims against.
-/

/-! ## A014969.P11894072143924081204

`A007096(2*n)`
-/

namespace A014969.P11894072143924081204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007096 (2 * n)

end

end A014969.P11894072143924081204

/-! ## A014969.P4154001212928994992

`A212318(2*n)`
-/

namespace A014969.P4154001212928994992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212318 (2 * n)

end

end A014969.P4154001212928994992

/-! ## A014969.P10235842835063520584

`A040000(n)*A131126(n)`
-/

namespace A014969.P10235842835063520584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A131126 n

end

end A014969.P10235842835063520584

/-! ## A014969.P3517347672343849140

`A036453(n+1)*A131126(n)`
-/

namespace A014969.P3517347672343849140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A131126 n

end

end A014969.P3517347672343849140

/-! ## A014969.P2475970148733272518

`A040000(n)*A208933(2*n)`
-/

namespace A014969.P2475970148733272518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A208933 (2 * n)

end

end A014969.P2475970148733272518

/-! ## A014969.P8835165095367978535

`A131126(n)*A280560(2*n)`
-/

namespace A014969.P8835165095367978535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131126 n * A280560 (2 * n)

end

end A014969.P8835165095367978535

/-! ## A014969.P15054777075715868999

`(2-A208274(2*n))*A208933(2*n)`
-/

namespace A014969.P15054777075715868999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A208274 (2 * n)) * A208933 (2 * n)

end

end A014969.P15054777075715868999

/-! ## A014969.P17010023466243442391

`A020639(∏{p}[4*7*n, #])*A131126(n)`
-/

namespace A014969.P17010023466243442391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (7 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (∏ p ∈ Nat.primeFactors (f1 n), p) * A131126 n

end

end A014969.P17010023466243442391

/-! ## A014969.P13091996679517828386

`A020639(A000010(n+2))*A131126(n)`
-/

namespace A014969.P13091996679517828386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000010 (n + 2)).toNat * A131126 n

end

end A014969.P13091996679517828386

/-! ## A014969.P1639694264594151669

`A210066(n)*A280560(n)`
-/

namespace A014969.P1639694264594151669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210066 n * A280560 n

end

end A014969.P1639694264594151669

/-! ## A014969.P3865952147966222977

`A040000(n)*A112128(2*n)`
-/

namespace A014969.P3865952147966222977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A112128 (2 * n)

end

end A014969.P3865952147966222977

/-! ## A014969.P1076765256133615171

`record[2*A112128(n)-A208604(n)]`
-/

namespace A014969.P1076765256133615171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A112128 n - A208604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014969.P1076765256133615171

/-! ## A014969.P15388393870807015028

`2*A112128(2*n)-A208604(2*n)`
-/

namespace A014969.P15388393870807015028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A112128 (2 * n) - A208604 (2 * n)

end

end A014969.P15388393870807015028

/-! ## A014969.P10125986928682104595

`abs(A139820(n))`
-/

namespace A014969.P10125986928682104595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A139820 n|

end

end A014969.P10125986928682104595

/-! ## A014969.P3986149393385953139

`A033999(n)*A139820(n)`
-/

namespace A014969.P3986149393385953139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A139820 n

end

end A014969.P3986149393385953139

/-! ## A014969.P2808600297161587028

`gcd(A000038(n), A139820(n))`
-/

namespace A014969.P2808600297161587028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A139820 n)

end

end A014969.P2808600297161587028

/-! ## A014969.P13653324856549659541

`lcm(A000034(n), A139820(n))`
-/

namespace A014969.P13653324856549659541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A139820 n)

end

end A014969.P13653324856549659541

/-! ## A014969.P15091445116421882604

`record[A189925(n)]`
-/

namespace A014969.P15091445116421882604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189925 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014969.P15091445116421882604

/-! ## A014969.P7864800870844989937

`record[A232358(n)]`
-/

namespace A014969.P7864800870844989937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232358 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014969.P7864800870844989937

/-!
# A014970: Expansion of (theta_3 / theta_4)^3.

The programs for A014970, there is no canonical definition to state claims against.
-/

/-! ## A014970.P2544162325494585623

`A103258(4*n)`
-/

namespace A014970.P2544162325494585623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (4 * n)

end

end A014970.P2544162325494585623

/-! ## A014970.P4260597328269328707

`record[A103258(A058281(n)-1)]`
-/

namespace A014970.P4260597328269328707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (A058281 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014970.P4260597328269328707

/-! ## A014970.P17138280806822369688

`record[A103258(A266072(n)-1)]`
-/

namespace A014970.P17138280806822369688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (A266072 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014970.P17138280806822369688

/-! ## A014970.P16038038862757963907

`record[A103258(A005843(A014681(n)))]`
-/

namespace A014970.P16038038862757963907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (A005843 (A014681 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014970.P16038038862757963907

/-! ## A014970.P13173492866783753293

`record[A103258(A153733(A019425(n)))]`
-/

namespace A014970.P13173492866783753293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (A153733 (A019425 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014970.P13173492866783753293

/-! ## A014970.P10902599205069596488

`record[A103258(A029578(A266072(n)))]`
-/

namespace A014970.P10902599205069596488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (A029578 (A266072 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014970.P10902599205069596488

/-! ## A014970.P7194184124734573182

`A103258(A008574(n))-A000007(n)`
-/

namespace A014970.P7194184124734573182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103258 (A008574 n).toNat - A000007 n

end

end A014970.P7194184124734573182

/-! ## A014970.P5639171673816659571

`∑{#}[n, A261647(#)*A261647(n-#)]`
-/

namespace A014970.P5639171673816659571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A261647 k * A261647 (n - k)

end

end A014970.P5639171673816659571

/-!
# A014971: Inverse of 962nd cyclotomic polynomial.

The programs for A014971, there is no canonical definition to state claims against.
-/

/-! ## A014971.P10458966427139793238

`A015933(2*n)`
-/

namespace A014971.P10458966427139793238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015933 (2 * n)

end

end A014971.P10458966427139793238

/-! ## A014971.P10193076403164696997

`A014490(n)*A033999(n)`
-/

namespace A014971.P10193076403164696997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014490 n * A033999 n

end

end A014971.P10193076403164696997

/-! ## A014971.P6085761474976000597

`A015595(A370132(n+1))`
-/

namespace A014971.P6085761474976000597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015595 (A370132 (n + 1)).toNat

end

end A014971.P6085761474976000597

/-! ## A014971.P12887129292104440600

`A015075(A175427(n+1))`
-/

namespace A014971.P12887129292104440600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015075 (A175427 (n + 1)).toNat

end

end A014971.P12887129292104440600

/-!
# A014972: Expansion of (theta_3(q) / theta_4(q) )^4 in powers of q; also of 1 / (1 - lambda(z)).

The programs for A014972, there is no canonical definition to state claims against.
-/

/-! ## A014972.P10060890929359938384

`A131126(2*n)`
-/

namespace A014972.P10060890929359938384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131126 (2 * n)

end

end A014972.P10060890929359938384

/-! ## A014972.P3087815697680496756

`A208933(4*n)`
-/

namespace A014972.P3087815697680496756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208933 (4 * n)

end

end A014972.P3087815697680496756

/-! ## A014972.P17553999164528225494

`A215348(A008574(n))`
-/

namespace A014972.P17553999164528225494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215348 (A008574 n).toNat

end

end A014972.P17553999164528225494

/-! ## A014972.P3568957808095279155

`ceil(A014969(2*n)/2)`
-/

namespace A014972.P3568957808095279155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A014969 (2 * n) : ℚ) / 2⌉

end

end A014972.P3568957808095279155

/-! ## A014972.P969565078243118138

`A097243(n)/A040000(n)`
-/

namespace A014972.P969565078243118138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097243 n : ℚ) / (A040000 n : ℚ)

end

end A014972.P969565078243118138

/-! ## A014972.P6620758515158953299

`A097243(n)/A036453(n+1)`
-/

namespace A014972.P6620758515158953299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097243 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A014972.P6620758515158953299

/-! ## A014972.P793727677343219538

`A014969(2*n)/A040000(n)`
-/

namespace A014972.P793727677343219538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014969 (2 * n) : ℚ) / (A040000 n : ℚ)

end

end A014972.P793727677343219538

/-! ## A014972.P12652967429618714390

`A097243(n)/A280560(2*n)`
-/

namespace A014972.P12652967429618714390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097243 n : ℚ) / (A280560 (2 * n) : ℚ)

end

end A014972.P12652967429618714390

/-! ## A014972.P9773947039185446891

`A014969(2*n)/A036453(n+1)`
-/

namespace A014972.P9773947039185446891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014969 (2 * n) : ℚ) / (A036453 (n + 1) : ℚ)

end

end A014972.P9773947039185446891

/-! ## A014972.P17700848260139133081

`A014969(2*n)/A280560(2*n)`
-/

namespace A014972.P17700848260139133081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014969 (2 * n) : ℚ) / (A280560 (2 * n) : ℚ)

end

end A014972.P17700848260139133081

/-! ## A014972.P2072070249033628202

`abs(A128692(n))`
-/

namespace A014972.P2072070249033628202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A128692 n|

end

end A014972.P2072070249033628202

/-! ## A014972.P5825247581465045409

`A033999(n)*A128692(n)`
-/

namespace A014972.P5825247581465045409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A128692 n

end

end A014972.P5825247581465045409

/-! ## A014972.P9198327992661081288

`gcd(A000038(n), A128692(n))`
-/

namespace A014972.P9198327992661081288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A128692 n)

end

end A014972.P9198327992661081288

/-! ## A014972.P16515549605012209491

`lcm(A000034(n), A128692(n))`
-/

namespace A014972.P16515549605012209491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A128692 n)

end

end A014972.P16515549605012209491

/-! ## A014972.P15516946139348019517

`A056594(2*n)*A128692(n)`
-/

namespace A014972.P15516946139348019517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * n) * A128692 n

end

end A014972.P15516946139348019517

/-! ## A014972.P5933349124824781872

`record[A210066(n)]`
-/

namespace A014972.P5933349124824781872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210066 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014972.P5933349124824781872

/-! ## A014972.P823787727980763698

`A210066(2*n)`
-/

namespace A014972.P823787727980763698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210066 (2 * n)

end

end A014972.P823787727980763698

/-! ## A014972.P2908679943117612193

`A112128(4*n)`
-/

namespace A014972.P2908679943117612193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112128 (4 * n)

end

end A014972.P2908679943117612193

/-! ## A014972.P10782045535613364144

`∑{#}[n, A014969(#)*A014969(n-#)]`
-/

namespace A014972.P10782045535613364144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A014969 k * A014969 (n - k)

end

end A014972.P10782045535613364144

/-!
# A014973: a(n) = n / gcd(n, (n-1)!).

The programs for A014973, the canonical program `A014973.P8485219593151367646` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014973 has offset 1).

The definition of A014973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014973.P8485219593151367646

`(n+1)/gcd(n+1, n!)`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014973

/-- `(n+1)/gcd(n+1, n!)` -/
def P8485219593151367646.Spec : Prop :=
  ∀ n, P8485219593151367646.a n = (A014973 (n + 1) : ℚ)

end A014973

/-! ## A014973.P13721270875762825570

`ceil(∏{d}[n+1, #^(#-n)])`
-/

namespace A014973.P13721270875762825570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ d ∈ Nat.divisors (f1 n), (d : ℚ) ^ ((d : ℤ) - (n : ℤ) : ℤ)⌉

end

end A014973.P13721270875762825570

namespace A014973

/-- `ceil(∏{d}[n+1, #^(#-n)])` -/
def P13721270875762825570.Spec : Prop :=
  ∀ n, P13721270875762825570.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P5946982332565743143

`∏{d}[∑{p}[1+n, C(#, n)], #]+char[3]`
-/

namespace A014973.P5946982332565743143
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), d + (if ∃ j, f3 j = n then 1 else 0)

end

end A014973.P5946982332565743143

namespace A014973

/-- `∏{d}[∑{p}[1+n, C(#, n)], #]+char[3]` -/
def P5946982332565743143.Spec : Prop :=
  ∀ n, (P5946982332565743143.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P15267387140765400979

`∏{p}[∏{p}[n+1, C(#, n)], #]+char[3]`
-/

namespace A014973.P15267387140765400979
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.choose p n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), p + (if ∃ j, f3 j = n then 1 else 0)

end

end A014973.P15267387140765400979

namespace A014973

/-- `∏{p}[∏{p}[n+1, C(#, n)], #]+char[3]` -/
def P15267387140765400979.Spec : Prop :=
  ∀ n, (P15267387140765400979.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P6644524000443098287

`∏{p}[C(∑{p}[n+1, #*val(n+1, #)], n), #]`
-/

namespace A014973.P6644524000443098287
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), p

end

end A014973.P6644524000443098287

namespace A014973

/-- `∏{p}[C(∑{p}[n+1, #*val(n+1, #)], n), #]` -/
def P6644524000443098287.Spec : Prop :=
  ∀ n, (P6644524000443098287.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P12014641333400032019

`A089026(n+1)+char[3]`
-/

namespace A014973.P12014641333400032019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A014973.P12014641333400032019

namespace A014973

/-- `A089026(n+1)+char[3]` -/
def P12014641333400032019.Spec : Prop :=
  ∀ n, P12014641333400032019.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P4869776458866985508

`gcd(xor(1, n), A007918(xor(1, n)))`
-/

namespace A014973.P4869776458866985508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.xor 1 n : ℤ) (A007918 (Nat.xor 1 n))

end

end A014973.P4869776458866985508

namespace A014973

/-- `gcd(xor(1, n), A007918(xor(1, n)))` -/
def P4869776458866985508.Spec : Prop :=
  ∀ n, (P4869776458866985508.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P1738389640000268314

`∏{p}[C(A025492(n+1), n), #]`
-/

namespace A014973.P1738389640000268314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025492 (n + 1)).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), p

end

end A014973.P1738389640000268314

namespace A014973

/-- `∏{p}[C(A025492(n+1), n), #]` -/
def P1738389640000268314.Spec : Prop :=
  ∀ n, (P1738389640000268314.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P6665490090984829295

`ceil((n+1)/A335405(n+1))`
-/

namespace A014973.P6665490090984829295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (A335405 (n + 1) : ℚ)⌉

end

end A014973.P6665490090984829295

namespace A014973

/-- `ceil((n+1)/A335405(n+1))` -/
def P6665490090984829295.Spec : Prop :=
  ∀ n, P6665490090984829295.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P4802562850129589808

`A089026((n+1)/gcd(1-n, ∑[n]))`
-/

namespace A014973.P4802562850129589808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.gcd (1 - (n : ℤ)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ))).toNat

end

end A014973.P4802562850129589808

namespace A014973

/-- `A089026((n+1)/gcd(1-n, ∑[n]))` -/
def P4802562850129589808.Spec : Prop :=
  ∀ n, P4802562850129589808.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P15204984296050007854

`∏{d}[C(A006530(n+1), n), #]+char[3]`
-/

namespace A014973.P15204984296050007854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (n + 1)).toNat n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), d + (if ∃ j, f2 j = n then 1 else 0)

end

end A014973.P15204984296050007854

namespace A014973

/-- `∏{d}[C(A006530(n+1), n), #]+char[3]` -/
def P15204984296050007854.Spec : Prop :=
  ∀ n, (P15204984296050007854.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P10565107161232935571

`(n+1)/(n+1-A061006(n+1))`
-/

namespace A014973.P10565107161232935571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((n + 1 : ℤ) - A061006 (n + 1) : ℚ)

end

end A014973.P10565107161232935571

namespace A014973

/-- `(n+1)/(n+1-A061006(n+1))` -/
def P10565107161232935571.Spec : Prop :=
  ∀ n, P10565107161232935571.a n = (A014973 (n + 1) : ℚ)

end A014973

/-! ## A014973.P3885797084276982093

`char[3]+n*C(2, A000005(n+1))+1`
-/

namespace A014973.P3885797084276982093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + (n * Nat.choose 2 (A000005 (n + 1)).toNat + 1)

end

end A014973.P3885797084276982093

namespace A014973

/-- `char[3]+n*C(2, A000005(n+1))+1` -/
def P3885797084276982093.Spec : Prop :=
  ∀ n, (P3885797084276982093.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P5213897851234797963

`(n+1)²/((n+1)²-A072230(n+1))`
-/

namespace A014973.P5213897851234797963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (((n + 1) ^ 2 : ℤ) - A072230 (n + 1) : ℚ)

end

end A014973.P5213897851234797963

namespace A014973

/-- `(n+1)²/((n+1)²-A072230(n+1))` -/
def P5213897851234797963.Spec : Prop :=
  ∀ n, P5213897851234797963.a n = (A014973 (n + 1) : ℚ)

end A014973

/-! ## A014973.P12438202884331574128

`A014963(A293303(n+1))`
-/

namespace A014973.P12438202884331574128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A293303 (n + 1)).toNat

end

end A014973.P12438202884331574128

namespace A014973

/-- `A014963(A293303(n+1))` -/
def P12438202884331574128.Spec : Prop :=
  ∀ n, P12438202884331574128.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P17100235878795674238

`A185013(n)+A089026(n+1)`
-/

namespace A014973.P17100235878795674238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185013 n + A089026 (n + 1)

end

end A014973.P17100235878795674238

namespace A014973

/-- `A185013(n)+A089026(n+1)` -/
def P17100235878795674238.Spec : Prop :=
  ∀ n, P17100235878795674238.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P11043045491246546464

`A267871(n)+A061006(n+1)`
-/

namespace A014973.P11043045491246546464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 n + A061006 (n + 1)

end

end A014973.P11043045491246546464

namespace A014973

/-- `A267871(n)+A061006(n+1)` -/
def P11043045491246546464.Spec : Prop :=
  ∀ n, P11043045491246546464.a n = A014973 (n + 1)

end A014973

/-! ## A014973.P8316525808879270275

`gcd(A068319(n+1), A118136(n))`
-/

namespace A014973.P8316525808879270275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A068319 (n + 1)) (A118136 n)

end

end A014973.P8316525808879270275

namespace A014973

/-- `gcd(A068319(n+1), A118136(n))` -/
def P8316525808879270275.Spec : Prop :=
  ∀ n, (P8316525808879270275.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P4779193963906413958

`gcd(A333806(n+1), A369033(n+1))`
-/

namespace A014973.P4779193963906413958
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A333806 (n + 1)) (A369033 (n + 1))

end

end A014973.P4779193963906413958

namespace A014973

/-- `gcd(A333806(n+1), A369033(n+1))` -/
def P4779193963906413958.Spec : Prop :=
  ∀ n, (P4779193963906413958.a n : ℤ) = A014973 (n + 1)

end A014973

/-! ## A014973.P1465015933842948340

`max(A061006(n+1), A089026(n+1))`
-/

namespace A014973.P1465015933842948340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A061006 (n + 1)) (A089026 (n + 1))

end

end A014973.P1465015933842948340

namespace A014973

/-- `max(A061006(n+1), A089026(n+1))` -/
def P1465015933842948340.Spec : Prop :=
  ∀ n, P1465015933842948340.a n = A014973 (n + 1)

end A014973

/-!
# A014974: Differences between successive locations of zeros in decimal expansion of Pi.

The programs for A014974, there is no canonical definition to state claims against.
-/

/-! ## A014974.P5886663985467477846

`A014976(n+2)-A014976(n+1)`
-/

namespace A014974.P5886663985467477846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014976 (n + 2) - A014976 (n + 1)

end

end A014974.P5886663985467477846

/-! ## A014974.P18408766001927843725

`Δ[A014976(1+n)]`
-/

namespace A014974.P18408766001927843725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014976 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014974.P18408766001927843725

/-! ## A014974.P3409443938906732230

`Δ[A037008(1+n)]`
-/

namespace A014974.P3409443938906732230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037008 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014974.P3409443938906732230

/-! ## A014974.P13699119090101383879

`Δ[abs(A014976(Δ[n²]-n)-1)]`
-/

namespace A014974.P13699119090101383879
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A014976 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat - 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A014974.P13699119090101383879

/-! ## A014974.P6652673498285110178

`A037008(n+2)-A037008(n+1)`
-/

namespace A014974.P6652673498285110178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037008 (n + 2) - A037008 (n + 1)

end

end A014974.P6652673498285110178

/-! ## A014974.P15670570217161487384

`Δ[eq[0, A000796(n)]]`
-/

namespace A014974.P15670570217161487384
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A014974.P15670570217161487384

/-! ## A014974.P6222970025636956026

`A139728(1+n)+1`
-/

namespace A014974.P6222970025636956026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139728 (1 + n) + 1

end

end A014974.P6222970025636956026

/-! ## A014974.P7174663636338313757

`Δ[lt[A086995(n+1), 1]]`
-/

namespace A014974.P7174663636338313757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086995 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A014974.P7174663636338313757

/-! ## A014974.P2064247574693496757

`Δ[eq[A119505(n+1), A155912(n)]]`
-/

namespace A014974.P2064247574693496757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119505 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155912 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A014974.P2064247574693496757

/-!
# A014975: Inverse of 966th cyclotomic polynomial.

The programs for A014975, there is no canonical definition to state claims against.
-/

/-! ## A014975.P2391572888196038183

`A015941(2*n)`
-/

namespace A014975.P2391572888196038183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015941 (2 * n)

end

end A014975.P2391572888196038183

/-! ## A014975.P9359316558661489290

`A014492(n)*A033999(n)`
-/

namespace A014975.P9359316558661489290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014492 n * A033999 n

end

end A014975.P9359316558661489290

/-! ## A014975.P2040693800379415543

`A014492(n)/or(A033999(n), A035263(n+1))`
-/

namespace A014975.P2040693800379415543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014492 n : ℚ) / (Int.lor (A033999 n) (A035263 (n + 1)) : ℚ)

end

end A014975.P2040693800379415543

/-!
# A014976: Successive locations of zeros in decimal expansion of Pi (where locations 1, 2, 3, ... correspond to digits 3, 1, 4, ...).

The programs for A014976, there is no canonical definition to state claims against.
-/

/-! ## A014976.P12231950264586686468

`A037008(n+1)+1`
-/

namespace A014976.P12231950264586686468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037008 (n + 1) + 1

end

end A014976.P12231950264586686468

/-! ## A014976.P11464143170227591611

`A005408(n)-(2*n-A037008(n-log2(1/2)))`
-/

namespace A014976.P11464143170227591611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ((2 * n : ℤ) - A037008 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat)

end

end A014976.P11464143170227591611

/-! ## A014976.P17681893114535909371

`eq[0, A000796(n)]+1`
-/

namespace A014976.P17681893114535909371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P17681893114535909371

/-! ## A014976.P6088626262522177373

`eq[0, A000796(abs(1-n))]`
-/

namespace A014976.P6088626262522177373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (|1 - (n : ℤ)|.toNat + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A014976.P6088626262522177373

/-! ## A014976.P3307813313530206659

`eq[1, A123152(n+1)]+1`
-/

namespace A014976.P3307813313530206659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123152 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P3307813313530206659

/-! ## A014976.P9357618846877374696

`lt[A000796(n+1), 1]+2`
-/

namespace A014976.P9357618846877374696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1 + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A014976.P9357618846877374696

/-! ## A014976.P15290428896391816033

`eq[0, A086994(n)]+1`
-/

namespace A014976.P15290428896391816033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P15290428896391816033

/-! ## A014976.P12479508328386443753

`eq[9, A030644(n)]+1`
-/

namespace A014976.P12479508328386443753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030644 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P12479508328386443753

/-! ## A014976.P646410069217350005

`eq[1, A059833(n+1)]+1`
-/

namespace A014976.P646410069217350005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059833 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P646410069217350005

/-! ## A014976.P7198541480051933214

`lt[A086995(n+1), 1]+1`
-/

namespace A014976.P7198541480051933214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086995 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A014976.P7198541480051933214

/-! ## A014976.P8804685683953192389

`A011760(A037008(n+1))`
-/

namespace A014976.P8804685683953192389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A037008 (n + 1)).toNat

end

end A014976.P8804685683953192389

/-! ## A014976.P5627425385239786076

`A020725(eq[0, A000796(n)])`
-/

namespace A014976.P5627425385239786076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014976.P5627425385239786076

/-! ## A014976.P7110876321688303673

`A065475(eq[0, A000796(n)])`
-/

namespace A014976.P7110876321688303673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014976.P7110876321688303673

/-! ## A014976.P10973685173840890823

`eq[1, A123152(A028310(n))]`
-/

namespace A014976.P10973685173840890823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123152 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A014976.P10973685173840890823

/-! ## A014976.P3277037989039339651

`eq[A054249(n+1), A062157(n)]+1`
-/

namespace A014976.P3277037989039339651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A014976.P3277037989039339651

/-! ## A014976.P14135899905520365416

`eq[6, A179104(n+1)]+1`
-/

namespace A014976.P14135899905520365416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P14135899905520365416

/-! ## A014976.P15548489195266446157

`eq[0, A110766(2*n+1)]+1`
-/

namespace A014976.P15548489195266446157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110766 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014976.P15548489195266446157

/-!
# A014977: Expansion of Molien series for automorphism group (2.Weyl(E6)) of E6 lattice.

The programs for A014977, there is no canonical definition to state claims against.
-/

/-! ## A014977.P10235438832493918678

`A008584(2*n)`
-/

namespace A014977.P10235438832493918678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008584 (2 * n)

end

end A014977.P10235438832493918678

/-! ## A014977.P2707725226999607967

`round(sqrt(A008584(A004277(n))²+1))`
-/

namespace A014977.P2707725226999607967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A008584 (A004277 n).toNat ^ 2 + 1 : ℝ))

end

end A014977.P2707725226999607967

/-! ## A014977.P17779696168994773898

`A008584(A004277(n))+A000007(n)`
-/

namespace A014977.P17779696168994773898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008584 (A004277 n).toNat + A000007 n

end

end A014977.P17779696168994773898

/-! ## A014977.P9960970288965982612

`A008584(A004277(n))-A057427(n)+1`
-/

namespace A014977.P9960970288965982612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008584 (A004277 n).toNat - A057427 n + 1

end

end A014977.P9960970288965982612

/-! ## A014977.P6083476726274723419

`A008584(A004277(n))+A025446(A326063(n+5))`
-/

namespace A014977.P6083476726274723419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008584 (A004277 n).toNat + A025446 (A326063 (n + 5)).toNat

end

end A014977.P6083476726274723419

/-!
# A014978: Inverse of 969th cyclotomic polynomial.

The programs for A014978, there is no canonical definition to state claims against.
-/

/-! ## A014978.P3454316674442854369

`A015947(n)*A033999(n)`
-/

namespace A014978.P3454316674442854369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015947 n * A033999 n

end

end A014978.P3454316674442854369

/-! ## A014978.P8849005501265885921

`A011649(n)*A015415(n)`
-/

namespace A014978.P8849005501265885921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011649 n * A015415 n

end

end A014978.P8849005501265885921

/-! ## A014978.P7213219390527828115

`A011649(n)*A015567(n)`
-/

namespace A014978.P7213219390527828115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011649 n * A015567 n

end

end A014978.P7213219390527828115

/-! ## A014978.P13953640370396794521

`A011649(n)*A015643(n)`
-/

namespace A014978.P13953640370396794521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011649 n * A015643 n

end

end A014978.P13953640370396794521

/-! ## A014978.P4896826830520028739

`A011649(n)*A015795(n)`
-/

namespace A014978.P4896826830520028739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011649 n * A015795 n

end

end A014978.P4896826830520028739

/-!
# A014979: Numbers that are both triangular and pentagonal.

The programs for A014979, the canonical program `A014979.P17127470399017052136` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014979 has offset 1).

The definition of A014979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014979.P9192493371538589151

`ogf((x+15x^2)/(1-195x+195x^2-x^3))`
-/

namespace A014979.P9192493371538589151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 15] [1, -195, 195, -1] n

end

end A014979.P9192493371538589151

namespace A014979

/-- `ogf((x+15x^2)/(1-195x+195x^2-x^3))` -/
def P9192493371538589151.Spec : Prop :=
  ∀ n, P9192493371538589151.a n = A014979 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9192493371538589151.correct : P9192493371538589151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014979, Nat.add_sub_cancel, A014979.P9192493371538589151.a, A014979.P17127470399017052136.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014979

/-! ## A014979.P17127470399017052136

`194*a(n-1)-a(n-2)+16` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014979

/-- `194*a(n-1)-a(n-2)+16` -/
def P17127470399017052136.Spec : Prop :=
  ∀ n, P17127470399017052136.a n = A014979 (n + 1)

theorem P17127470399017052136.correct : P17127470399017052136.Spec := by
  intro n
  simp only [A014979, Nat.add_sub_cancel]

end A014979

/-! ## A014979.P6232962467989902584

`C(1+A046175(n), 2)`
-/

namespace A014979.P6232962467989902584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A046175 n).toNat 2

end

end A014979.P6232962467989902584

namespace A014979

/-- `C(1+A046175(n), 2)` -/
def P6232962467989902584.Spec : Prop :=
  ∀ n, (P6232962467989902584.a n : ℤ) = A014979 (n + 1)

end A014979

/-! ## A014979.P11791010712333298570

`C(A101879(2*n), 2)`
-/

namespace A014979.P11791010712333298570
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A101879 (2 * n)).toNat 2

end

end A014979.P11791010712333298570

namespace A014979

/-- `C(A101879(2*n), 2)` -/
def P11791010712333298570.Spec : Prop :=
  ∀ n, (P11791010712333298570.a n : ℤ) = A014979 (n + 1)

end A014979

/-! ## A014979.P10611404227401155286

`A076139(comp[2*(n+1)])`
-/

namespace A014979.P10611404227401155286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076139 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A014979.P10611404227401155286

namespace A014979

/-- `A076139(comp[2*(n+1)])` -/
def P10611404227401155286.Spec : Prop :=
  ∀ n, P10611404227401155286.a n = A014979 (n + 1)

end A014979

/-!
# A014980: a(n+1) = floor(a(n)/2) * ceiling(a(n)/2), a(0) = 5.

The programs for A014980, there is no canonical definition to state claims against.
-/

/-! ## A014980.P6974565506800793397

`record[floor((T(n-1,k)/2)²)]` with `a(0)=5`
-/

namespace A014980.P6974565506800793397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  ⌊(((SequenceMachineLib.triUp f1 n : ℤ) : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014980.P6974565506800793397

/-! ## A014980.P3293342820226977301

`record[floor((T(n-1,k-1)/2)²)]` with `a(0)=5`
-/

namespace A014980.P3293342820226977301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  ⌊(((SequenceMachineLib.triUpLeft f1 n : ℤ) : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014980.P3293342820226977301

/-! ## A014980.P12823631312124796839

`record[round((T(n-2,k)/2)²)]` with `a(0)=5`
-/

namespace A014980.P12823631312124796839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  SequenceMachineLib.roundAway ((((SequenceMachineLib.triUp2 f1 n : ℤ) : ℚ) / 2) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014980.P12823631312124796839

/-! ## A014980.P13821689455698084048

`floor((a(n-1)/2)²)` with `a(0)=5`
-/

namespace A014980.P13821689455698084048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌊((a (n - 1) : ℚ) / 2) ^ 2⌋

end

end A014980.P13821689455698084048

/-! ## A014980.P10452450638398455020

`round((a(n-1)/2)²)` with `a(0)=5`
-/

namespace A014980.P10452450638398455020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  SequenceMachineLib.roundAway (((a (n - 1) : ℚ) / 2) ^ 2)

end

end A014980.P10452450638398455020

/-!
# A014981: a(n) = c(prime(n))/prime(n), where c = Perrin sequence A001608 (starting 0,2,3,...) and prime(n) is the n-th prime.

The programs for A014981, the canonical program `A014981.P11963563921865860456` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014981 has offset 1).

The definition of A014981 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014981.P11963563921865860456

`A113788(p?[xor(1, n)])`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A014981

/-- `A113788(p?[xor(1, n)])` -/
def P11963563921865860456.Spec : Prop :=
  ∀ n, P11963563921865860456.a n = A014981 (n + 1)

theorem P11963563921865860456.correct : P11963563921865860456.Spec := by
  intro n
  simp only [A014981, Nat.add_sub_cancel]

end A014981

/-! ## A014981.P7831690754064141027

`A127687(p?[comp[n²]])`
-/

namespace A014981.P7831690754064141027
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127687 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A014981.P7831690754064141027

namespace A014981

/-- `A127687(p?[comp[n²]])` -/
def P7831690754064141027.Spec : Prop :=
  ∀ n, P7831690754064141027.a n = A014981 (n + 1)

end A014981

/-! ## A014981.P12215768601662045387

`A018243(A162786(n+2))`
-/

namespace A014981.P12215768601662045387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018243 (A162786 (n + 2)).toNat

end

end A014981.P12215768601662045387

namespace A014981

/-- `A018243(A162786(n+2))` -/
def P12215768601662045387.Spec : Prop :=
  ∀ n, P12215768601662045387.a n = A014981 (n + 1)

end A014981

/-! ## A014981.P11115903528612827390

`A001608(A000040(n+1))/A000040(n+1)`
-/

namespace A014981.P11115903528612827390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001608 (A000040 (n + 1)).toNat : ℚ) / (A000040 (n + 1) : ℚ)

end

end A014981.P11115903528612827390

namespace A014981

/-- `A001608(A000040(n+1))/A000040(n+1)` -/
def P11115903528612827390.Spec : Prop :=
  ∀ n, P11115903528612827390.a n = (A014981 (n + 1) : ℚ)

end A014981

/-!
# A014982: Number of "coherent" reduced decompositions for the longest permutation n n-1 n-2 ... 3 2 1 in the symmetric group on n letters.

The programs for A014982, there is no canonical definition to state claims against.
-/

/-! ## A014982.P3927787230438325095

`A175495(∏[A342517(2^n-1)])`
-/

namespace A014982.P3927787230438325095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342517 (2 ^ n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175495 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A014982.P3927787230438325095

/-!
# A014983: a(n) = (1 - (-3)^n)/4.

The programs for A014983, the canonical program `A014983.P2520798701644474411` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014983 has offset 0).

The definition of A014983 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014983.anchor (n : ℕ) : (A014983 n : ℚ) = (1 - (-3) ^ n : ℚ) / 4` in `Proof.A014.A014983`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014983.P4243611312958373198

`ogf(x/(1+2x-3x^2))`
-/

namespace A014983.P4243611312958373198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, 2, -3] n

end

end A014983.P4243611312958373198

namespace A014983

/-- `ogf(x/(1+2x-3x^2))` -/
def P4243611312958373198.Spec : Prop :=
  ∀ n, P4243611312958373198.a n = A014983 n

end A014983

/-! ## A014983.P10419227499805426756

`a(n-1)+(-3)^(n-1)` with `a(0)=0`
-/

namespace A014983.P10419227499805426756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (-3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A014983.P10419227499805426756

namespace A014983

/-- `a(n-1)+(-3)^(n-1)` -/
def P10419227499805426756.Spec : Prop :=
  ∀ n, P10419227499805426756.a n = (A014983 n : ℚ)

end A014983

/-! ## A014983.P11933017260358448092

`A084222(n)-1`
-/

namespace A014983.P11933017260358448092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084222 n - 1

end

end A014983.P11933017260358448092

namespace A014983

/-- `A084222(n)-1` -/
def P11933017260358448092.Spec : Prop :=
  ∀ n, P11933017260358448092.a n = A014983 n

end A014983

/-! ## A014983.P2520798701644474411

`(1-(-3)^n)/4`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014983

/-- `(1-(-3)^n)/4` -/
def P2520798701644474411.Spec : Prop :=
  ∀ n, P2520798701644474411.a n = (A014983 n : ℚ)

end A014983

/-! ## A014983.P4953429462498731933

`∑[ogf(x/(1+3x))]`
-/

namespace A014983.P4953429462498731933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, 3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014983.P4953429462498731933

namespace A014983

/-- `∑[ogf(x/(1+3x))]` -/
def P4953429462498731933.Spec : Prop :=
  ∀ n, P4953429462498731933.a n = A014983 n

end A014983

/-! ## A014983.P10911462262927568883

`1-3*a(n-1)` with `a(0)=0`
-/

namespace A014983.P10911462262927568883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - 3 * a (n - 1)

end

end A014983.P10911462262927568883

namespace A014983

/-- `1-3*a(n-1)` -/
def P10911462262927568883.Spec : Prop :=
  ∀ n, P10911462262927568883.a n = A014983 n

end A014983

/-! ## A014983.P346720553331441105

`1-a(n-1)/cot(atan(3))` with `a(0)=0`
-/

namespace A014983.P346720553331441105
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  1 - a (n - 1) / Real.cot (Real.arctan (3 : ℝ))

end

end A014983.P346720553331441105

namespace A014983

/-- `1-a(n-1)/cot(atan(3))` -/
def P346720553331441105.Spec : Prop :=
  ∀ n, P346720553331441105.a n = (A014983 n : ℝ)

end A014983

/-! ## A014983.P2554300708571658189

`1-a(n-1)/sqrt(1/9)` with `a(0)=0`
-/

namespace A014983.P2554300708571658189
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  1 - a (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

end

end A014983.P2554300708571658189

namespace A014983

/-- `1-a(n-1)/sqrt(1/9)` -/
def P2554300708571658189.Spec : Prop :=
  ∀ n, P2554300708571658189.a n = (A014983 n : ℝ)

end A014983

/-! ## A014983.P14498230733893428359

`∑{#}[n-1, (-3)^(n-1-#)]`
-/

namespace A014983.P14498230733893428359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-3 : ℚ) ^ ((n : ℤ) - 1 - (k : ℤ) : ℤ)

end

end A014983.P14498230733893428359

namespace A014983

/-- `∑{#}[n-1, (-3)^(n-1-#)]` -/
def P14498230733893428359.Spec : Prop :=
  ∀ n, P14498230733893428359.a n = (A014983 n : ℚ)

end A014983

/-! ## A014983.P16457561881968450041

`a(n-1)/(2/3-1)+1` with `a(0)=0`
-/

namespace A014983.P16457561881968450041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) / ((2 : ℚ) / 3 - 1) + 1

end

end A014983.P16457561881968450041

namespace A014983

/-- `a(n-1)/(2/3-1)+1` -/
def P16457561881968450041.Spec : Prop :=
  ∀ n, P16457561881968450041.a n = (A014983 n : ℚ)

end A014983

/-! ## A014983.P744688647078446182

`1-a(n-1)-a(n-1)-a(n-1)` with `a(0)=0`
-/

namespace A014983.P744688647078446182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - a (n - 1) - a (n - 1) - a (n - 1)

end

end A014983.P744688647078446182

namespace A014983

/-- `1-a(n-1)-a(n-1)-a(n-1)` -/
def P744688647078446182.Spec : Prop :=
  ∀ n, P744688647078446182.a n = A014983 n

end A014983

/-! ## A014983.P11999562831144845043

`1-A084567(n)`
-/

namespace A014983.P11999562831144845043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A084567 n

end

end A014983.P11999562831144845043

namespace A014983

/-- `1-A084567(n)` -/
def P11999562831144845043.Spec : Prop :=
  ∀ n, P11999562831144845043.a n = A014983 n

end A014983

/-! ## A014983.P477651417188391919

`floor(A165553(n)/2)`
-/

namespace A014983.P477651417188391919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A165553 n : ℚ) / 2⌋

end

end A014983.P477651417188391919

namespace A014983

/-- `floor(A165553(n)/2)` -/
def P477651417188391919.Spec : Prop :=
  ∀ n, P477651417188391919.a n = A014983 n

end A014983

/-! ## A014983.P9185214696914866306

`ceil(A341463(n)/2)`
-/

namespace A014983.P9185214696914866306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A341463 n : ℚ) / 2⌉

end

end A014983.P9185214696914866306

namespace A014983

/-- `ceil(A341463(n)/2)` -/
def P9185214696914866306.Spec : Prop :=
  ∀ n, P9185214696914866306.a n = A014983 n

end A014983

/-! ## A014983.P1548548488940218686

`floor((1-A076040(n))/2)`
-/

namespace A014983.P1548548488940218686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 - A076040 n : ℚ) / 2⌋

end

end A014983.P1548548488940218686

namespace A014983

/-- `floor((1-A076040(n))/2)` -/
def P1548548488940218686.Spec : Prop :=
  ∀ n, P1548548488940218686.a n = A014983 n

end A014983

/-! ## A014983.P3147840742559359281

`∑[A141413(n+1)]+1`
-/

namespace A014983.P3147840742559359281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A014983.P3147840742559359281

namespace A014983

/-- `∑[A141413(n+1)]+1` -/
def P3147840742559359281.Spec : Prop :=
  ∀ n, P3147840742559359281.a n = A014983 n

end A014983

/-! ## A014983.P3217252671244849923

`A015518(n)*A062157(n)`
-/

namespace A014983.P3217252671244849923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015518 n * A062157 n

end

end A014983.P3217252671244849923

namespace A014983

/-- `A015518(n)*A062157(n)` -/
def P3217252671244849923.Spec : Prop :=
  ∀ n, P3217252671244849923.a n = A014983 n

end A014983

/-! ## A014983.P12183643488083314223

`A015518(n)*A033999(n+1)`
-/

namespace A014983.P12183643488083314223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015518 n * A033999 (n + 1)

end

end A014983.P12183643488083314223

namespace A014983

/-- `A015518(n)*A033999(n+1)` -/
def P12183643488083314223.Spec : Prop :=
  ∀ n, P12183643488083314223.a n = A014983 n

end A014983

/-! ## A014983.P12150295713943501513

`1-A033999(n)*A054878(n)`
-/

namespace A014983.P12150295713943501513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A033999 n * A054878 n

end

end A014983.P12150295713943501513

namespace A014983

/-- `1-A033999(n)*A054878(n)` -/
def P12150295713943501513.Spec : Prop :=
  ∀ n, P12150295713943501513.a n = A014983 n

end A014983

/-! ## A014983.P4522123153456338880

`(A015518(n)-A054878(n))*A015518(n)`
-/

namespace A014983.P4522123153456338880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A015518 n - A054878 n) * A015518 n

end

end A014983.P4522123153456338880

namespace A014983

/-- `(A015518(n)-A054878(n))*A015518(n)` -/
def P4522123153456338880.Spec : Prop :=
  ∀ n, P4522123153456338880.a n = A014983 n

end A014983

/-!
# A014984: Inverse of 975th cyclotomic polynomial.

The programs for A014984, there is no canonical definition to state claims against.
-/

/-! ## A014984.P9811110763581753888

`A014019(n)*A015959(n)`
-/

namespace A014984.P9811110763581753888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014019 n * A015959 n

end

end A014984.P9811110763581753888

/-! ## A014984.P2017637642930117775

`A015959(n)*A016379(n)`
-/

namespace A014984.P2017637642930117775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015959 n * A016379 n

end

end A014984.P2017637642930117775

/-!
# A014985: a(n) = (1 - (-4)^n)/5.

The programs for A014985, the canonical program `A014985.P10132656760204407163` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014985 has offset 1).

The definition of A014985 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014985.anchor (n : ℕ) : (A014985 (n + 1) : ℚ) = (1 - (-4) ^ (n + 1) : ℚ) / 5` in `Proof.A014.A014985`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014985.P11601673400176267865

`ogf(1/(1+3x-4x^2))`
-/

namespace A014985.P11601673400176267865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 3, -4] n

end

end A014985.P11601673400176267865

namespace A014985

/-- `ogf(1/(1+3x-4x^2))` -/
def P11601673400176267865.Spec : Prop :=
  ∀ n, P11601673400176267865.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P10132656760204407163

`(1-(-4)^(n+1))/5`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014985

/-- `(1-(-4)^(n+1))/5` -/
def P10132656760204407163.Spec : Prop :=
  ∀ n, P10132656760204407163.a n = (A014985 (n + 1) : ℚ)

end A014985

/-! ## A014985.P13268195542771194199

`∑[ogf(1/(1+4x))]`
-/

namespace A014985.P13268195542771194199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P13268195542771194199

namespace A014985

/-- `∑[ogf(1/(1+4x))]` -/
def P13268195542771194199.Spec : Prop :=
  ∀ n, P13268195542771194199.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P6300119439383777464

`or(1, ∑[(-4)^n])`
-/

namespace A014985.P6300119439383777464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-4) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014985.P6300119439383777464

namespace A014985

/-- `or(1, ∑[(-4)^n])` -/
def P6300119439383777464.Spec : Prop :=
  ∀ n, P6300119439383777464.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P11668406319855211699

`1-4*a(n-1)` with `a(0)=1`
-/

namespace A014985.P11668406319855211699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 4 * a (n - 1)

end

end A014985.P11668406319855211699

namespace A014985

/-- `1-4*a(n-1)` -/
def P11668406319855211699.Spec : Prop :=
  ∀ n, P11668406319855211699.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P17840427223312129915

`a(n-1)+(-4)^n` with `a(0)=1`
-/

namespace A014985.P17840427223312129915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-4) ^ n

end

end A014985.P17840427223312129915

namespace A014985

/-- `a(n-1)+(-4)^n` -/
def P17840427223312129915.Spec : Prop :=
  ∀ n, P17840427223312129915.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P15224235318394963838

`xor(-4^n, a(n-1))` with `a(0)=1`
-/

namespace A014985.P15224235318394963838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (-(4 ^ n : ℤ)) (a (n - 1))

end

end A014985.P15224235318394963838

namespace A014985

/-- `xor(-4^n, a(n-1))` -/
def P15224235318394963838.Spec : Prop :=
  ∀ n, P15224235318394963838.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P18073679372478100223

`1-a(n-1)/(1/2)²` with `a(0)=1`
-/

namespace A014985.P18073679372478100223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) / ((1 : ℚ) / 2) ^ 2

end

end A014985.P18073679372478100223

namespace A014985

/-- `1-a(n-1)/(1/2)²` -/
def P18073679372478100223.Spec : Prop :=
  ∀ n, P18073679372478100223.a n = (A014985 (n + 1) : ℚ)

end A014985

/-! ## A014985.P158839707271174528

`∑[a(n-1)/(3/4-1)]` with `a(0)=1`
-/

namespace A014985.P158839707271174528
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / ((3 : ℚ) / 4 - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P158839707271174528

namespace A014985

/-- `∑[a(n-1)/(3/4-1)]` -/
def P158839707271174528.Spec : Prop :=
  ∀ n, P158839707271174528.a n = (A014985 (n + 1) : ℚ)

end A014985

/-! ## A014985.P13536343212420737763

`a(n-1)/(3/4-1)+1` with `a(0)=1`
-/

namespace A014985.P13536343212420737763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((3 : ℚ) / 4 - 1) + 1

end

end A014985.P13536343212420737763

namespace A014985

/-- `a(n-1)/(3/4-1)+1` -/
def P13536343212420737763.Spec : Prop :=
  ∀ n, P13536343212420737763.a n = (A014985 (n + 1) : ℚ)

end A014985

/-! ## A014985.P8987841985076891083

`1-floor(a(n-1)/(1-3/4))` with `a(0)=1`
-/

namespace A014985.P8987841985076891083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - ⌊(a (n - 1) : ℚ) / (1 - (3 : ℚ) / 4)⌋

end

end A014985.P8987841985076891083

namespace A014985

/-- `1-floor(a(n-1)/(1-3/4))` -/
def P8987841985076891083.Spec : Prop :=
  ∀ n, P8987841985076891083.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P15808576860201782298

`1-a(n-1)-a(n-1)-a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A014985.P15808576860201782298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) - a (n - 1) - a (n - 1) - a (n - 1)

end

end A014985.P15808576860201782298

namespace A014985

/-- `1-a(n-1)-a(n-1)-a(n-1)-a(n-1)` -/
def P15808576860201782298.Spec : Prop :=
  ∀ n, P15808576860201782298.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P4153391962293990536

`∑[A262710(n)]`
-/

namespace A014985.P4153391962293990536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262710 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P4153391962293990536

namespace A014985

/-- `∑[A262710(n)]` -/
def P4153391962293990536.Spec : Prop :=
  ∀ n, P4153391962293990536.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P964277176099894153

`A077950(4*n)`
-/

namespace A014985.P964277176099894153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077950 (4 * n)

end

end A014985.P964277176099894153

namespace A014985

/-- `A077950(4*n)` -/
def P964277176099894153.Spec : Prop :=
  ∀ n, P964277176099894153.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P2639057396918259718

`A077973(4*n)`
-/

namespace A014985.P2639057396918259718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077973 (4 * n)

end

end A014985.P2639057396918259718

namespace A014985

/-- `A077973(4*n)` -/
def P2639057396918259718.Spec : Prop :=
  ∀ n, P2639057396918259718.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P5101244283953121986

`∑[A164111(2*n)]`
-/

namespace A014985.P5101244283953121986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164111 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P5101244283953121986

namespace A014985

/-- `∑[A164111(2*n)]` -/
def P5101244283953121986.Spec : Prop :=
  ∀ n, P5101244283953121986.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P17668858980169661171

`∑[A009116(4*n)]`
-/

namespace A014985.P17668858980169661171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P17668858980169661171

namespace A014985

/-- `∑[A009116(4*n)]` -/
def P17668858980169661171.Spec : Prop :=
  ∀ n, P17668858980169661171.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P16446877693881665124

`∑[A078069(4*n)]`
-/

namespace A014985.P16446877693881665124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078069 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P16446877693881665124

namespace A014985

/-- `∑[A078069(4*n)]` -/
def P16446877693881665124.Spec : Prop :=
  ∀ n, P16446877693881665124.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P12524009337270155951

`∑[A099087(4*n)]`
-/

namespace A014985.P12524009337270155951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P12524009337270155951

namespace A014985

/-- `∑[A099087(4*n)]` -/
def P12524009337270155951.Spec : Prop :=
  ∀ n, P12524009337270155951.a n = A014985 (n + 1)

end A014985

/-! ## A014985.P8015483279565282011

`∑[A108520(4*n)]`
-/

namespace A014985.P8015483279565282011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108520 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014985.P8015483279565282011

namespace A014985

/-- `∑[A108520(4*n)]` -/
def P8015483279565282011.Spec : Prop :=
  ∀ n, P8015483279565282011.a n = A014985 (n + 1)

end A014985

/-!
# A014986: a(n) = (1 - (-5)^n)/6.

The programs for A014986, the canonical program `A014986.P14612529213181998698` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014986 has offset 1).

The definition of A014986 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014986.anchor (n : ℕ) : (A014986 (n + 1) : ℚ) = (1 - (-5) ^ (n + 1) : ℚ) / 6` in `Proof.A014.A014986`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014986.P17045346579846188722

`ogf(1/(1+4x-5x^2))`
-/

namespace A014986.P17045346579846188722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 4, -5] n

end

end A014986.P17045346579846188722

namespace A014986

/-- `ogf(1/(1+4x-5x^2))` -/
def P17045346579846188722.Spec : Prop :=
  ∀ n, P17045346579846188722.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P14612529213181998698

`(1-(-5)^(n+1))/6`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014986

/-- `(1-(-5)^(n+1))/6` -/
def P14612529213181998698.Spec : Prop :=
  ∀ n, P14612529213181998698.a n = (A014986 (n + 1) : ℚ)

end A014986

/-! ## A014986.P11056977470868293105

`∑[ogf(1/(1+5x))]`
-/

namespace A014986.P11056977470868293105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 5] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014986.P11056977470868293105

namespace A014986

/-- `∑[ogf(1/(1+5x))]` -/
def P11056977470868293105.Spec : Prop :=
  ∀ n, P11056977470868293105.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P16869078857148741169

`∑[or(1, (-5)^n)]`
-/

namespace A014986.P16869078857148741169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-5) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014986.P16869078857148741169

namespace A014986

/-- `∑[or(1, (-5)^n)]` -/
def P16869078857148741169.Spec : Prop :=
  ∀ n, P16869078857148741169.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P1098744854704868046

`∑[xor(1, (-5)^n)+1]`
-/

namespace A014986.P1098744854704868046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((-5) ^ n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014986.P1098744854704868046

namespace A014986

/-- `∑[xor(1, (-5)^n)+1]` -/
def P1098744854704868046.Spec : Prop :=
  ∀ n, P1098744854704868046.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P13035614165826985469

`1-5*a(n-1)` with `a(0)=1`
-/

namespace A014986.P13035614165826985469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 5 * a (n - 1)

end

end A014986.P13035614165826985469

namespace A014986

/-- `1-5*a(n-1)` -/
def P13035614165826985469.Spec : Prop :=
  ∀ n, P13035614165826985469.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P534424466187580261

`a(n-1)+(-5)^n` with `a(0)=1`
-/

namespace A014986.P534424466187580261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-5) ^ n

end

end A014986.P534424466187580261

namespace A014986

/-- `a(n-1)+(-5)^n` -/
def P534424466187580261.Spec : Prop :=
  ∀ n, P534424466187580261.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P15759858199368844719

`a(n-1)/(4/5-1)+1` with `a(0)=1`
-/

namespace A014986.P15759858199368844719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((4 : ℚ) / 5 - 1) + 1

end

end A014986.P15759858199368844719

namespace A014986

/-- `a(n-1)/(4/5-1)+1` -/
def P15759858199368844719.Spec : Prop :=
  ∀ n, P15759858199368844719.a n = (A014986 (n + 1) : ℚ)

end A014986

/-! ## A014986.P4927649989808842321

`1-a(n-1)/(1-4/5)` with `a(0)=1`
-/

namespace A014986.P4927649989808842321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) / (1 - (4 : ℚ) / 5)

end

end A014986.P4927649989808842321

namespace A014986

/-- `1-a(n-1)/(1-4/5)` -/
def P4927649989808842321.Spec : Prop :=
  ∀ n, P4927649989808842321.a n = (A014986 (n + 1) : ℚ)

end A014986

/-! ## A014986.P8761360976839497810

`1-a(n-1)-a(n-1)-a(n-1)-a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A014986.P8761360976839497810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) - a (n - 1) - a (n - 1) - a (n - 1) - a (n - 1)

end

end A014986.P8761360976839497810

namespace A014986

/-- `1-a(n-1)-a(n-1)-a(n-1)-a(n-1)-a(n-1)` -/
def P8761360976839497810.Spec : Prop :=
  ∀ n, P8761360976839497810.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P595366636017465924

`A166122(n+1)-1`
-/

namespace A014986.P595366636017465924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166122 (n + 1) - 1

end

end A014986.P595366636017465924

namespace A014986

/-- `A166122(n+1)-1` -/
def P595366636017465924.Spec : Prop :=
  ∀ n, P595366636017465924.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P18249356785079193012

`A015531(n+1)*A033999(n)`
-/

namespace A014986.P18249356785079193012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015531 (n + 1) * A033999 n

end

end A014986.P18249356785079193012

namespace A014986

/-- `A015531(n+1)*A033999(n)` -/
def P18249356785079193012.Spec : Prop :=
  ∀ n, P18249356785079193012.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P5814393182239743719

`A015531(n+1)*A062157(n+1)`
-/

namespace A014986.P5814393182239743719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015531 (n + 1) * A062157 (n + 1)

end

end A014986.P5814393182239743719

namespace A014986

/-- `A015531(n+1)*A062157(n+1)` -/
def P5814393182239743719.Spec : Prop :=
  ∀ n, P5814393182239743719.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P10794410286093821687

`(1-A010673(n))*A015531(n+1)`
-/

namespace A014986.P10794410286093821687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A010673 n) * A015531 (n + 1)

end

end A014986.P10794410286093821687

namespace A014986

/-- `(1-A010673(n))*A015531(n+1)` -/
def P10794410286093821687.Spec : Prop :=
  ∀ n, P10794410286093821687.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P9387301845335325023

`A015531(n+1)*A133730(2*n)`
-/

namespace A014986.P9387301845335325023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015531 (n + 1) * A133730 (2 * n)

end

end A014986.P9387301845335325023

namespace A014986

/-- `A015531(n+1)*A133730(2*n)` -/
def P9387301845335325023.Spec : Prop :=
  ∀ n, P9387301845335325023.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P4243543527622782271

`(1-2*A000035(n))*A015531(n+1)`
-/

namespace A014986.P4243543527622782271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - 2 * A000035 n) * A015531 (n + 1)

end

end A014986.P4243543527622782271

namespace A014986

/-- `(1-2*A000035(n))*A015531(n+1)` -/
def P4243543527622782271.Spec : Prop :=
  ∀ n, P4243543527622782271.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P4532487294004153845

`(A054878(n)-A015518(n))*A083425(n)`
-/

namespace A014986.P4532487294004153845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054878 n - A015518 n) * A083425 n

end

end A014986.P4532487294004153845

namespace A014986

/-- `(A054878(n)-A015518(n))*A083425(n)` -/
def P4532487294004153845.Spec : Prop :=
  ∀ n, P4532487294004153845.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P15120068744972631177

`(A054878(n)-A015518(n))*A015531(n+1)`
-/

namespace A014986.P15120068744972631177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054878 n - A015518 n) * A015531 (n + 1)

end

end A014986.P15120068744972631177

namespace A014986

/-- `(A054878(n)-A015518(n))*A015531(n+1)` -/
def P15120068744972631177.Spec : Prop :=
  ∀ n, P15120068744972631177.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P6345452809546160595

`(A078008(n)-A001045(n))*A015531(n+1)`
-/

namespace A014986.P6345452809546160595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078008 n - A001045 n) * A015531 (n + 1)

end

end A014986.P6345452809546160595

namespace A014986

/-- `(A078008(n)-A001045(n))*A015531(n+1)` -/
def P6345452809546160595.Spec : Prop :=
  ∀ n, P6345452809546160595.a n = A014986 (n + 1)

end A014986

/-! ## A014986.P1242121251868498511

`(A109499(n)-A015521(n))*A015531(n+1)`
-/

namespace A014986.P1242121251868498511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109499 n - A015521 n) * A015531 (n + 1)

end

end A014986.P1242121251868498511

namespace A014986

/-- `(A109499(n)-A015521(n))*A015531(n+1)` -/
def P1242121251868498511.Spec : Prop :=
  ∀ n, P1242121251868498511.a n = A014986 (n + 1)

end A014986

/-!
# A014987: a(n) = (1 - (-6)^n)/7.

The programs for A014987, the canonical program `A014987.P4138448751311621155` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014987 has offset 1).

The definition of A014987 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014987.anchor (n : ℕ) : (A014987 (n + 1) : ℚ) = (1 - (-6) ^ (n + 1) : ℚ) / 7` in `Proof.A014.A014987`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014987.P17886395600977748273

`ogf(1/(1+5x-6x^2))`
-/

namespace A014987.P17886395600977748273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 5, -6] n

end

end A014987.P17886395600977748273

namespace A014987

/-- `ogf(1/(1+5x-6x^2))` -/
def P17886395600977748273.Spec : Prop :=
  ∀ n, P17886395600977748273.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P4138448751311621155

`(1-(-6)^(n+1))/7`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014987

/-- `(1-(-6)^(n+1))/7` -/
def P4138448751311621155.Spec : Prop :=
  ∀ n, P4138448751311621155.a n = (A014987 (n + 1) : ℚ)

end A014987

/-! ## A014987.P10009627498005241263

`∑[ogf(1/(1+6x))]`
-/

namespace A014987.P10009627498005241263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014987.P10009627498005241263

namespace A014987

/-- `∑[ogf(1/(1+6x))]` -/
def P10009627498005241263.Spec : Prop :=
  ∀ n, P10009627498005241263.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P10043963121837763553

`or(1, ∑[(-6)^n])`
-/

namespace A014987.P10043963121837763553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-6) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014987.P10043963121837763553

namespace A014987

/-- `or(1, ∑[(-6)^n])` -/
def P10043963121837763553.Spec : Prop :=
  ∀ n, P10043963121837763553.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P1095159037806206663

`∑[(-6)^and(n, n)]`
-/

namespace A014987.P1095159037806206663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-6) ^ Nat.land n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014987.P1095159037806206663

namespace A014987

/-- `∑[(-6)^and(n, n)]` -/
def P1095159037806206663.Spec : Prop :=
  ∀ n, P1095159037806206663.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P7279987124347690222

`∑{#}[n, (-6)^(n-#)]`
-/

namespace A014987.P7279987124347690222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-6 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A014987.P7279987124347690222

namespace A014987

/-- `∑{#}[n, (-6)^(n-#)]` -/
def P7279987124347690222.Spec : Prop :=
  ∀ n, P7279987124347690222.a n = (A014987 (n + 1) : ℚ)

end A014987

/-! ## A014987.P3901345700167919301

`1-6*a(n-1)` with `a(0)=1`
-/

namespace A014987.P3901345700167919301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 6 * a (n - 1)

end

end A014987.P3901345700167919301

namespace A014987

/-- `1-6*a(n-1)` -/
def P3901345700167919301.Spec : Prop :=
  ∀ n, P3901345700167919301.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P6598888525100188977

`a(n-1)+(-6)^n` with `a(0)=1`
-/

namespace A014987.P6598888525100188977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-6) ^ n

end

end A014987.P6598888525100188977

namespace A014987

/-- `a(n-1)+(-6)^n` -/
def P6598888525100188977.Spec : Prop :=
  ∀ n, P6598888525100188977.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P15496530326836931618

`1-a(n-1)/cot(atan(6))` with `a(0)=1`
-/

namespace A014987.P15496530326836931618
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) / Real.cot (Real.arctan (6 : ℝ))

end

end A014987.P15496530326836931618

namespace A014987

/-- `1-a(n-1)/cot(atan(6))` -/
def P15496530326836931618.Spec : Prop :=
  ∀ n, P15496530326836931618.a n = (A014987 (n + 1) : ℝ)

end A014987

/-! ## A014987.P14272486305423567332

`∑[A000400(n)*A033999(n)]`
-/

namespace A014987.P14272486305423567332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014987.P14272486305423567332

namespace A014987

/-- `∑[A000400(n)*A033999(n)]` -/
def P14272486305423567332.Spec : Prop :=
  ∀ n, P14272486305423567332.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P16395378598112929853

`A015540(n+1)*A033999(n)`
-/

namespace A014987.P16395378598112929853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015540 (n + 1) * A033999 n

end

end A014987.P16395378598112929853

namespace A014987

/-- `A015540(n+1)*A033999(n)` -/
def P16395378598112929853.Spec : Prop :=
  ∀ n, P16395378598112929853.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P16812165426534722610

`2-∑[A099856(n)*A123344(n)]`
-/

namespace A014987.P16812165426534722610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099856 n * A123344 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014987.P16812165426534722610

namespace A014987

/-- `2-∑[A099856(n)*A123344(n)]` -/
def P16812165426534722610.Spec : Prop :=
  ∀ n, P16812165426534722610.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P7302228898858358159

`A015540(n+1)*A062157(n+1)`
-/

namespace A014987.P7302228898858358159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015540 (n + 1) * A062157 (n + 1)

end

end A014987.P7302228898858358159

namespace A014987

/-- `A015540(n+1)*A062157(n+1)` -/
def P7302228898858358159.Spec : Prop :=
  ∀ n, P7302228898858358159.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P1749688689624563955

`(1-A010673(n))*A015540(n+1)`
-/

namespace A014987.P1749688689624563955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A010673 n) * A015540 (n + 1)

end

end A014987.P1749688689624563955

namespace A014987

/-- `(1-A010673(n))*A015540(n+1)` -/
def P1749688689624563955.Spec : Prop :=
  ∀ n, P1749688689624563955.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P3662512058601168456

`1-A033999(n+1)*A109501(n+1)`
-/

namespace A014987.P3662512058601168456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A033999 (n + 1) * A109501 (n + 1)

end

end A014987.P3662512058601168456

namespace A014987

/-- `1-A033999(n+1)*A109501(n+1)` -/
def P3662512058601168456.Spec : Prop :=
  ∀ n, P3662512058601168456.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P9759128919689172586

`A056594(2*n)*A109501(n+1)+1`
-/

namespace A014987.P9759128919689172586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * n) * A109501 (n + 1) + 1

end

end A014987.P9759128919689172586

namespace A014987

/-- `A056594(2*n)*A109501(n+1)+1` -/
def P9759128919689172586.Spec : Prop :=
  ∀ n, P9759128919689172586.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P11300766647521115082

`(A054878(n)-A015518(n))*A015540(n+1)`
-/

namespace A014987.P11300766647521115082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054878 n - A015518 n) * A015540 (n + 1)

end

end A014987.P11300766647521115082

namespace A014987

/-- `(A054878(n)-A015518(n))*A015540(n+1)` -/
def P11300766647521115082.Spec : Prop :=
  ∀ n, P11300766647521115082.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P14671088866221698294

`(A109499(n)-A015521(n))*A015540(n+1)`
-/

namespace A014987.P14671088866221698294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109499 n - A015521 n) * A015540 (n + 1)

end

end A014987.P14671088866221698294

namespace A014987

/-- `(A109499(n)-A015521(n))*A015540(n+1)` -/
def P14671088866221698294.Spec : Prop :=
  ∀ n, P14671088866221698294.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P3351098114143011070

`(A109500(n)-A015531(n))*A015540(n+1)`
-/

namespace A014987.P3351098114143011070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109500 n - A015531 n) * A015540 (n + 1)

end

end A014987.P3351098114143011070

namespace A014987

/-- `(A109500(n)-A015531(n))*A015540(n+1)` -/
def P3351098114143011070.Spec : Prop :=
  ∀ n, P3351098114143011070.a n = A014987 (n + 1)

end A014987

/-! ## A014987.P12094328520539951095

`(A109501(n)-A015540(n))*A015540(n+1)`
-/

namespace A014987.P12094328520539951095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109501 n - A015540 n) * A015540 (n + 1)

end

end A014987.P12094328520539951095

namespace A014987

/-- `(A109501(n)-A015540(n))*A015540(n+1)` -/
def P12094328520539951095.Spec : Prop :=
  ∀ n, P12094328520539951095.a n = A014987 (n + 1)

end A014987

/-!
# A014988: Inverse of 979th cyclotomic polynomial.

The programs for A014988, there is no canonical definition to state claims against.
-/

/-! ## A014988.P8762308856944962764

`A016266(A204293(2*n+1)+A061909(n+3))`
-/

namespace A014988.P8762308856944962764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016266 (A204293 (2 * n + 1) + A061909 (n + 3)).toNat

end

end A014988.P8762308856944962764

/-!
# A014989: a(n) = (1 - (-7)^n)/8.

The programs for A014989, the canonical program `A014989.P1783099611716390492` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014989 has offset 1).

The definition of A014989 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014989.anchor (n : ℕ) : (A014989 (n + 1) : ℚ) = (1 - (-7) ^ (n + 1) : ℚ) / 8` in `Proof.A014.A014989`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014989.P10377299001883843345

`ogf(1/(1+6x-7x^2))`
-/

namespace A014989.P10377299001883843345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 6, -7] n

end

end A014989.P10377299001883843345

namespace A014989

/-- `ogf(1/(1+6x-7x^2))` -/
def P10377299001883843345.Spec : Prop :=
  ∀ n, P10377299001883843345.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P1783099611716390492

`(1-(-7)^(n+1))/8`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014989

/-- `(1-(-7)^(n+1))/8` -/
def P1783099611716390492.Spec : Prop :=
  ∀ n, P1783099611716390492.a n = (A014989 (n + 1) : ℚ)

end A014989

/-! ## A014989.P16968029264139372872

`∑[ogf(1/(1+7x))]`
-/

namespace A014989.P16968029264139372872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 7] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014989.P16968029264139372872

namespace A014989

/-- `∑[ogf(1/(1+7x))]` -/
def P16968029264139372872.Spec : Prop :=
  ∀ n, P16968029264139372872.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P5144116450209008751

`∑[or(1, (-7)^n)]`
-/

namespace A014989.P5144116450209008751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-7) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014989.P5144116450209008751

namespace A014989

/-- `∑[or(1, (-7)^n)]` -/
def P5144116450209008751.Spec : Prop :=
  ∀ n, P5144116450209008751.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P9162623484979660334

`∑{#}[n, (-7)^(n-#)]`
-/

namespace A014989.P9162623484979660334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-7 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A014989.P9162623484979660334

namespace A014989

/-- `∑{#}[n, (-7)^(n-#)]` -/
def P9162623484979660334.Spec : Prop :=
  ∀ n, P9162623484979660334.a n = (A014989 (n + 1) : ℚ)

end A014989

/-! ## A014989.P5395794826620924031

`1-7*a(n-1)` with `a(0)=1`
-/

namespace A014989.P5395794826620924031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 7 * a (n - 1)

end

end A014989.P5395794826620924031

namespace A014989

/-- `1-7*a(n-1)` -/
def P5395794826620924031.Spec : Prop :=
  ∀ n, P5395794826620924031.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P1205966502078291307

`a(n-1)+(-7)^n` with `a(0)=1`
-/

namespace A014989.P1205966502078291307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-7) ^ n

end

end A014989.P1205966502078291307

namespace A014989

/-- `a(n-1)+(-7)^n` -/
def P1205966502078291307.Spec : Prop :=
  ∀ n, P1205966502078291307.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P18404551811581494641

`1-a(n-1)/(1-6/7)` with `a(0)=1`
-/

namespace A014989.P18404551811581494641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) / (1 - (6 : ℚ) / 7)

end

end A014989.P18404551811581494641

namespace A014989

/-- `1-a(n-1)/(1-6/7)` -/
def P18404551811581494641.Spec : Prop :=
  ∀ n, P18404551811581494641.a n = (A014989 (n + 1) : ℚ)

end A014989

/-! ## A014989.P846841778022085758

`A015552(n+1)*A056594(2*n)`
-/

namespace A014989.P846841778022085758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015552 (n + 1) * A056594 (2 * n)

end

end A014989.P846841778022085758

namespace A014989

/-- `A015552(n+1)*A056594(2*n)` -/
def P846841778022085758.Spec : Prop :=
  ∀ n, P846841778022085758.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P10794161640804382705

`(A054878(n)-A015518(n))*A015552(n+1)`
-/

namespace A014989.P10794161640804382705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054878 n - A015518 n) * A015552 (n + 1)

end

end A014989.P10794161640804382705

namespace A014989

/-- `(A054878(n)-A015518(n))*A015552(n+1)` -/
def P10794161640804382705.Spec : Prop :=
  ∀ n, P10794161640804382705.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P3210535026526245874

`(A078008(n)-A001045(n))*A015552(n+1)`
-/

namespace A014989.P3210535026526245874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078008 n - A001045 n) * A015552 (n + 1)

end

end A014989.P3210535026526245874

namespace A014989

/-- `(A078008(n)-A001045(n))*A015552(n+1)` -/
def P3210535026526245874.Spec : Prop :=
  ∀ n, P3210535026526245874.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P8363893392039213606

`(A109499(n)-A015521(n))*A015552(n+1)`
-/

namespace A014989.P8363893392039213606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109499 n - A015521 n) * A015552 (n + 1)

end

end A014989.P8363893392039213606

namespace A014989

/-- `(A109499(n)-A015521(n))*A015552(n+1)` -/
def P8363893392039213606.Spec : Prop :=
  ∀ n, P8363893392039213606.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P11249169843586079566

`(A015552(n+1)-A271427(n))*A015552(n+1)`
-/

namespace A014989.P11249169843586079566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A015552 (n + 1) - A271427 n) * A015552 (n + 1)

end

end A014989.P11249169843586079566

namespace A014989

/-- `(A015552(n+1)-A271427(n))*A015552(n+1)` -/
def P11249169843586079566.Spec : Prop :=
  ∀ n, P11249169843586079566.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P5526228069279248473

`(A093134(n)-A015565(n))*A015552(n+1)`
-/

namespace A014989.P5526228069279248473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A093134 n - A015565 n) * A015552 (n + 1)

end

end A014989.P5526228069279248473

namespace A014989

/-- `(A093134(n)-A015565(n))*A015552(n+1)` -/
def P5526228069279248473.Spec : Prop :=
  ∀ n, P5526228069279248473.a n = A014989 (n + 1)

end A014989

/-! ## A014989.P3542691275354154969

`A015552(n+1)/A014992(n+1)*A015585(n+1)`
-/

namespace A014989.P3542691275354154969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015552 (n + 1) : ℚ) / (A014992 (n + 1) : ℚ) * (A015585 (n + 1) : ℚ)

end

end A014989.P3542691275354154969

namespace A014989

/-- `A015552(n+1)/A014992(n+1)*A015585(n+1)` -/
def P3542691275354154969.Spec : Prop :=
  ∀ n, P3542691275354154969.a n = (A014989 (n + 1) : ℚ)

end A014989

/-!
# A014990: a(n) = (1 - (-8)^n)/9.

The programs for A014990, the canonical program `A014990.P13013437655060514213` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014990 has offset 1).

The definition of A014990 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014990.anchor (n : ℕ) : (A014990 (n + 1) : ℚ) = (1 - (-8) ^ (n + 1) : ℚ) / 9` in `Proof.A014.A014990`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014990.P9099001452152652699

`ogf(1/(1+7x-8x^2))`
-/

namespace A014990.P9099001452152652699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 7, -8] n

end

end A014990.P9099001452152652699

namespace A014990

/-- `ogf(1/(1+7x-8x^2))` -/
def P9099001452152652699.Spec : Prop :=
  ∀ n, P9099001452152652699.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P11688930632471218094

`(-1)^(n+2)*A015565(n+1)`
-/

namespace A014990.P11688930632471218094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 2) * A015565 (n + 1)

end

end A014990.P11688930632471218094

namespace A014990

/-- `(-1)^(n+2)*A015565(n+1)` -/
def P11688930632471218094.Spec : Prop :=
  ∀ n, P11688930632471218094.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P13013437655060514213

`(1-(-8)^(n+1))/9`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014990

/-- `(1-(-8)^(n+1))/9` -/
def P13013437655060514213.Spec : Prop :=
  ∀ n, P13013437655060514213.a n = (A014990 (n + 1) : ℚ)

end A014990

/-! ## A014990.P18180798919563421963

`∑[ogf(1/(1+8x))]`
-/

namespace A014990.P18180798919563421963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P18180798919563421963

namespace A014990

/-- `∑[ogf(1/(1+8x))]` -/
def P18180798919563421963.Spec : Prop :=
  ∀ n, P18180798919563421963.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P17300570089605824572

`or(1, ∑[(-8)^n])`
-/

namespace A014990.P17300570089605824572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-8) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014990.P17300570089605824572

namespace A014990

/-- `or(1, ∑[(-8)^n])` -/
def P17300570089605824572.Spec : Prop :=
  ∀ n, P17300570089605824572.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P3404221051821244587

`1-8*a(n-1)` with `a(0)=1`
-/

namespace A014990.P3404221051821244587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 8 * a (n - 1)

end

end A014990.P3404221051821244587

namespace A014990

/-- `1-8*a(n-1)` -/
def P3404221051821244587.Spec : Prop :=
  ∀ n, P3404221051821244587.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P6223499858008722918

`a(n-1)+(-8)^n` with `a(0)=1`
-/

namespace A014990.P6223499858008722918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-8) ^ n

end

end A014990.P6223499858008722918

namespace A014990

/-- `a(n-1)+(-8)^n` -/
def P6223499858008722918.Spec : Prop :=
  ∀ n, P6223499858008722918.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P17913726290247463530

`xor(-8^n, a(n-1))` with `a(0)=1`
-/

namespace A014990.P17913726290247463530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (-(8 ^ n : ℤ)) (a (n - 1))

end

end A014990.P17913726290247463530

namespace A014990

/-- `xor(-8^n, a(n-1))` -/
def P17913726290247463530.Spec : Prop :=
  ∀ n, P17913726290247463530.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P16357490902990577194

`∑[a(n-1)/(7/8-1)]` with `a(0)=1`
-/

namespace A014990.P16357490902990577194
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / ((7 : ℚ) / 8 - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P16357490902990577194

namespace A014990

/-- `∑[a(n-1)/(7/8-1)]` -/
def P16357490902990577194.Spec : Prop :=
  ∀ n, P16357490902990577194.a n = (A014990 (n + 1) : ℚ)

end A014990

/-! ## A014990.P17762143553111347982

`1-a(n-1)/(1/2)^3` with `a(0)=1`
-/

namespace A014990.P17762143553111347982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) / ((1 : ℚ) / 2) ^ 3

end

end A014990.P17762143553111347982

namespace A014990

/-- `1-a(n-1)/(1/2)^3` -/
def P17762143553111347982.Spec : Prop :=
  ∀ n, P17762143553111347982.a n = (A014990 (n + 1) : ℚ)

end A014990

/-! ## A014990.P2262829795301619917

`∑[A120580(3*n)]`
-/

namespace A014990.P2262829795301619917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120580 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P2262829795301619917

namespace A014990

/-- `∑[A120580(3*n)]` -/
def P2262829795301619917.Spec : Prop :=
  ∀ n, P2262829795301619917.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P7264950748404623044

`∑[A122803(3*n)]`
-/

namespace A014990.P7264950748404623044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P7264950748404623044

namespace A014990

/-- `∑[A122803(3*n)]` -/
def P7264950748404623044.Spec : Prop :=
  ∀ n, P7264950748404623044.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P10670904765274902161

`∑[A128018(3*n)]`
-/

namespace A014990.P10670904765274902161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128018 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P10670904765274902161

namespace A014990

/-- `∑[A128018(3*n)]` -/
def P10670904765274902161.Spec : Prop :=
  ∀ n, P10670904765274902161.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P17452992864083329253

`∑[A138230(3*n)]`
-/

namespace A014990.P17452992864083329253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138230 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P17452992864083329253

namespace A014990

/-- `∑[A138230(3*n)]` -/
def P17452992864083329253.Spec : Prop :=
  ∀ n, P17452992864083329253.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P13919975166704338953

`∑[A122803(n)^3]`
-/

namespace A014990.P13919975166704338953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P13919975166704338953

namespace A014990

/-- `∑[A122803(n)^3]` -/
def P13919975166704338953.Spec : Prop :=
  ∀ n, P13919975166704338953.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P18336313412021431400

`A328824(3*(n+1))`
-/

namespace A014990.P18336313412021431400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328824 (3 * (n + 1))

end

end A014990.P18336313412021431400

namespace A014990

/-- `A328824(3*(n+1))` -/
def P18336313412021431400.Spec : Prop :=
  ∀ n, P18336313412021431400.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P13501022073276745040

`∑[A123344(n+1)^3]`
-/

namespace A014990.P13501022073276745040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123344 (n + 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014990.P13501022073276745040

namespace A014990

/-- `∑[A123344(n+1)^3]` -/
def P13501022073276745040.Spec : Prop :=
  ∀ n, P13501022073276745040.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P15478053166133104449

`A015565(n+1)*A033999(n)`
-/

namespace A014990.P15478053166133104449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015565 (n + 1) * A033999 n

end

end A014990.P15478053166133104449

namespace A014990

/-- `A015565(n+1)*A033999(n)` -/
def P15478053166133104449.Spec : Prop :=
  ∀ n, P15478053166133104449.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P17133351455861725317

`A015565(n+1)*A062157(n+1)`
-/

namespace A014990.P17133351455861725317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015565 (n + 1) * A062157 (n + 1)

end

end A014990.P17133351455861725317

namespace A014990

/-- `A015565(n+1)*A062157(n+1)` -/
def P17133351455861725317.Spec : Prop :=
  ∀ n, P17133351455861725317.a n = A014990 (n + 1)

end A014990

/-! ## A014990.P14535006721034756007

`1-A033999(n+1)*A093134(n+1)`
-/

namespace A014990.P14535006721034756007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A033999 (n + 1) * A093134 (n + 1)

end

end A014990.P14535006721034756007

namespace A014990

/-- `1-A033999(n+1)*A093134(n+1)` -/
def P14535006721034756007.Spec : Prop :=
  ∀ n, P14535006721034756007.a n = A014990 (n + 1)

end A014990

/-!
# A014991: a(n) = (1 - (-9)^n)/10.

The programs for A014991, the canonical program `A014991.P13669135332137643226` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014991 has offset 1).

The definition of A014991 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014991.anchor (n : ℕ) : (A014991 (n + 1) : ℚ) = (1 - (-9) ^ (n + 1) : ℚ) / 10` in `Proof.A014.A014991`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014991.P12585914117794670293

`ogf(1/(1+8x-9x^2))`
-/

namespace A014991.P12585914117794670293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 8, -9] n

end

end A014991.P12585914117794670293

namespace A014991

/-- `ogf(1/(1+8x-9x^2))` -/
def P12585914117794670293.Spec : Prop :=
  ∀ n, P12585914117794670293.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P13669135332137643226

`(1-(-9)^(n+1))/10`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014991

/-- `(1-(-9)^(n+1))/10` -/
def P13669135332137643226.Spec : Prop :=
  ∀ n, P13669135332137643226.a n = (A014991 (n + 1) : ℚ)

end A014991

/-! ## A014991.P401229985022265405

`∑[ogf(1/(1+9x))]`
-/

namespace A014991.P401229985022265405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014991.P401229985022265405

namespace A014991

/-- `∑[ogf(1/(1+9x))]` -/
def P401229985022265405.Spec : Prop :=
  ∀ n, P401229985022265405.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P14011366208350728974

`∑[or(1, (-9)^n)]`
-/

namespace A014991.P14011366208350728974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-9) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014991.P14011366208350728974

namespace A014991

/-- `∑[or(1, (-9)^n)]` -/
def P14011366208350728974.Spec : Prop :=
  ∀ n, P14011366208350728974.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P10145228818067803187

`∑[(-9)^gcd(n, n)]`
-/

namespace A014991.P10145228818067803187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-9) ^ Nat.gcd n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014991.P10145228818067803187

namespace A014991

/-- `∑[(-9)^gcd(n, n)]` -/
def P10145228818067803187.Spec : Prop :=
  ∀ n, P10145228818067803187.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P3738662222597151206

`∑{#}[n, (-9)^(n-#)]`
-/

namespace A014991.P3738662222597151206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-9 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A014991.P3738662222597151206

namespace A014991

/-- `∑{#}[n, (-9)^(n-#)]` -/
def P3738662222597151206.Spec : Prop :=
  ∀ n, P3738662222597151206.a n = (A014991 (n + 1) : ℚ)

end A014991

/-! ## A014991.P3632466738041269369

`1-9*a(n-1)` with `a(0)=1`
-/

namespace A014991.P3632466738041269369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 9 * a (n - 1)

end

end A014991.P3632466738041269369

namespace A014991

/-- `1-9*a(n-1)` -/
def P3632466738041269369.Spec : Prop :=
  ∀ n, P3632466738041269369.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P6440253077539295601

`a(n-1)+(-9)^n` with `a(0)=1`
-/

namespace A014991.P6440253077539295601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-9) ^ n

end

end A014991.P6440253077539295601

namespace A014991

/-- `a(n-1)+(-9)^n` -/
def P6440253077539295601.Spec : Prop :=
  ∀ n, P6440253077539295601.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P13323167932631417765

`∑[(-dr(3^(n+1)))^n]`
-/

namespace A014991.P13323167932631417765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(SequenceMachineLib.digitalRoot (3 ^ (n + 1) : ℤ) : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014991.P13323167932631417765

namespace A014991

/-- `∑[(-dr(3^(n+1)))^n]` -/
def P13323167932631417765.Spec : Prop :=
  ∀ n, P13323167932631417765.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P4330744938086655173

`1-a(n-1)/(1/3)²` with `a(0)=1`
-/

namespace A014991.P4330744938086655173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - 1) / ((1 : ℚ) / 3) ^ 2

end

end A014991.P4330744938086655173

namespace A014991

/-- `1-a(n-1)/(1/3)²` -/
def P4330744938086655173.Spec : Prop :=
  ∀ n, P4330744938086655173.a n = (A014991 (n + 1) : ℚ)

end A014991

/-! ## A014991.P13472905335899148284

`A015577(n+1)*A062157(n+1)`
-/

namespace A014991.P13472905335899148284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015577 (n + 1) * A062157 (n + 1)

end

end A014991.P13472905335899148284

namespace A014991

/-- `A015577(n+1)*A062157(n+1)` -/
def P13472905335899148284.Spec : Prop :=
  ∀ n, P13472905335899148284.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P3935835341962997430

`A112030(2*n)*A178543(2*n)+1`
-/

namespace A014991.P3935835341962997430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112030 (2 * n) * A178543 (2 * n) + 1

end

end A014991.P3935835341962997430

namespace A014991

/-- `A112030(2*n)*A178543(2*n)+1` -/
def P3935835341962997430.Spec : Prop :=
  ∀ n, P3935835341962997430.a n = A014991 (n + 1)

end A014991

/-! ## A014991.P12705829355566267105

`(A109501(n)-A015540(n))*A015577(n+1)`
-/

namespace A014991.P12705829355566267105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109501 n - A015540 n) * A015577 (n + 1)

end

end A014991.P12705829355566267105

namespace A014991

/-- `(A109501(n)-A015540(n))*A015577(n+1)` -/
def P12705829355566267105.Spec : Prop :=
  ∀ n, P12705829355566267105.a n = A014991 (n + 1)

end A014991

/-!
# A014992: a(n) = (1 - (-10)^n)/11.

The programs for A014992, the canonical program `A014992.P2267750818581843375` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014992 has offset 1).

The definition of A014992 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014992.anchor (n : ℕ) : (A014992 (n + 1) : ℚ) = (1 - (-10) ^ (n + 1) : ℚ) / 11` in `Proof.A014.A014992`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014992.P10391808345087649656

`ogf(1/(1+9x-10x^2))`
-/

namespace A014992.P10391808345087649656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 9, -10] n

end

end A014992.P10391808345087649656

namespace A014992

/-- `ogf(1/(1+9x-10x^2))` -/
def P10391808345087649656.Spec : Prop :=
  ∀ n, P10391808345087649656.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P7690352131051261852

`(-1)^(n+2)*A015585(n+1)`
-/

namespace A014992.P7690352131051261852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 2) * A015585 (n + 1)

end

end A014992.P7690352131051261852

namespace A014992

/-- `(-1)^(n+2)*A015585(n+1)` -/
def P7690352131051261852.Spec : Prop :=
  ∀ n, P7690352131051261852.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P2267750818581843375

`(1-(-10)^(n+1))/11`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014992

/-- `(1-(-10)^(n+1))/11` -/
def P2267750818581843375.Spec : Prop :=
  ∀ n, P2267750818581843375.a n = (A014992 (n + 1) : ℚ)

end A014992

/-! ## A014992.P13357712361664175687

`∑[ogf(1/(1+10x))]`
-/

namespace A014992.P13357712361664175687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014992.P13357712361664175687

namespace A014992

/-- `∑[ogf(1/(1+10x))]` -/
def P13357712361664175687.Spec : Prop :=
  ∀ n, P13357712361664175687.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P10900662200767876406

`or(1, ∑[(-10)^n])`
-/

namespace A014992.P10900662200767876406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-10) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014992.P10900662200767876406

namespace A014992

/-- `or(1, ∑[(-10)^n])` -/
def P10900662200767876406.Spec : Prop :=
  ∀ n, P10900662200767876406.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P9163298940133497316

`∑{#}[n, (-10)^(n-#)]`
-/

namespace A014992.P9163298940133497316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-10 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A014992.P9163298940133497316

namespace A014992

/-- `∑{#}[n, (-10)^(n-#)]` -/
def P9163298940133497316.Spec : Prop :=
  ∀ n, P9163298940133497316.a n = (A014992 (n + 1) : ℚ)

end A014992

/-! ## A014992.P6939396719912559918

`1-10*a(n-1)` with `a(0)=1`
-/

namespace A014992.P6939396719912559918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 10 * a (n - 1)

end

end A014992.P6939396719912559918

namespace A014992

/-- `1-10*a(n-1)` -/
def P6939396719912559918.Spec : Prop :=
  ∀ n, P6939396719912559918.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P4951408504510893309

`a(n-1)+(-10)^n` with `a(0)=1`
-/

namespace A014992.P4951408504510893309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-10) ^ n

end

end A014992.P4951408504510893309

namespace A014992

/-- `a(n-1)+(-10)^n` -/
def P4951408504510893309.Spec : Prop :=
  ∀ n, P4951408504510893309.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P1778912602400525664

`A015585(n+1)*A101455(2*n+1)`
-/

namespace A014992.P1778912602400525664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015585 (n + 1) * A101455 (2 * n + 1)

end

end A014992.P1778912602400525664

namespace A014992

/-- `A015585(n+1)*A101455(2*n+1)` -/
def P1778912602400525664.Spec : Prop :=
  ∀ n, P1778912602400525664.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P5442114985150593889

`∑[A103461(n)]-n`
-/

namespace A014992.P5442114985150593889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103461 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A014992.P5442114985150593889

namespace A014992

/-- `∑[A103461(n)]-n` -/
def P5442114985150593889.Spec : Prop :=
  ∀ n, P5442114985150593889.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P130674403655687520

`A001489(n)+∑[A103461(n)]`
-/

namespace A014992.P130674403655687520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103461 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014992.P130674403655687520

namespace A014992

/-- `A001489(n)+∑[A103461(n)]` -/
def P130674403655687520.Spec : Prop :=
  ∀ n, P130674403655687520.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P8129495339103945394

`Δ[A056830(n)]*A033999(n)`
-/

namespace A014992.P8129495339103945394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A033999 n

end

end A014992.P8129495339103945394

namespace A014992

/-- `Δ[A056830(n)]*A033999(n)` -/
def P8129495339103945394.Spec : Prop :=
  ∀ n, P8129495339103945394.a n = A014992 (n + 1)

end A014992

/-! ## A014992.P12710251368545846814

`A279053(n)-A056830(A052928(n+1))`
-/

namespace A014992.P12710251368545846814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279053 n - A056830 (A052928 (n + 1)).toNat

end

end A014992.P12710251368545846814

namespace A014992

/-- `A279053(n)-A056830(A052928(n+1))` -/
def P12710251368545846814.Spec : Prop :=
  ∀ n, P12710251368545846814.a n = A014992 (n + 1)

end A014992

/-!
# A014993: a(n) = (1 - (-11)^n)/12.

The programs for A014993, the canonical program `A014993.P11999899681209808891` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014993 has offset 1).

The definition of A014993 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014993.anchor (n : ℕ) : (A014993 (n + 1) : ℚ) = (1 - (-11) ^ (n + 1) : ℚ) / 12` in `Proof.A014.A014993`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014993.P10187291626949347784

`ogf(1/(1+10x-11x^2))`
-/

namespace A014993.P10187291626949347784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 10, -11] n

end

end A014993.P10187291626949347784

namespace A014993

/-- `ogf(1/(1+10x-11x^2))` -/
def P10187291626949347784.Spec : Prop :=
  ∀ n, P10187291626949347784.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P11999899681209808891

`(1-(-11)^(n+1))/12`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014993

/-- `(1-(-11)^(n+1))/12` -/
def P11999899681209808891.Spec : Prop :=
  ∀ n, P11999899681209808891.a n = (A014993 (n + 1) : ℚ)

end A014993

/-! ## A014993.P3376597934329647066

`∑[ogf(1/(1+11x))]`
-/

namespace A014993.P3376597934329647066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 11] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014993.P3376597934329647066

namespace A014993

/-- `∑[ogf(1/(1+11x))]` -/
def P3376597934329647066.Spec : Prop :=
  ∀ n, P3376597934329647066.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P10959056160688369546

`∑[or(1, (-11)^n)]`
-/

namespace A014993.P10959056160688369546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-11) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014993.P10959056160688369546

namespace A014993

/-- `∑[or(1, (-11)^n)]` -/
def P10959056160688369546.Spec : Prop :=
  ∀ n, P10959056160688369546.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P8831421068778828836

`1-11*a(n-1)` with `a(0)=1`
-/

namespace A014993.P8831421068778828836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 11 * a (n - 1)

end

end A014993.P8831421068778828836

namespace A014993

/-- `1-11*a(n-1)` -/
def P8831421068778828836.Spec : Prop :=
  ∀ n, P8831421068778828836.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P10385949095469454715

`a(n-1)+(-11)^n` with `a(0)=1`
-/

namespace A014993.P10385949095469454715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-11) ^ n

end

end A014993.P10385949095469454715

namespace A014993

/-- `a(n-1)+(-11)^n` -/
def P10385949095469454715.Spec : Prop :=
  ∀ n, P10385949095469454715.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P16233088674729703695

`∑[A001020(n)*A033999(n)]`
-/

namespace A014993.P16233088674729703695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001020 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014993.P16233088674729703695

namespace A014993

/-- `∑[A001020(n)*A033999(n)]` -/
def P16233088674729703695.Spec : Prop :=
  ∀ n, P16233088674729703695.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P9046065935241203127

`A015592(n+1)*A033999(n)`
-/

namespace A014993.P9046065935241203127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015592 (n + 1) * A033999 n

end

end A014993.P9046065935241203127

namespace A014993

/-- `A015592(n+1)*A033999(n)` -/
def P9046065935241203127.Spec : Prop :=
  ∀ n, P9046065935241203127.a n = A014993 (n + 1)

end A014993

/-! ## A014993.P4192728253014007194

`A014983(n+1)/A015518(n+1)*A015592(n+1)`
-/

namespace A014993.P4192728253014007194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014983 (n + 1) : ℚ) / (A015518 (n + 1) : ℚ) * (A015592 (n + 1) : ℚ)

end

end A014993.P4192728253014007194

namespace A014993

/-- `A014983(n+1)/A015518(n+1)*A015592(n+1)` -/
def P4192728253014007194.Spec : Prop :=
  ∀ n, P4192728253014007194.a n = (A014993 (n + 1) : ℚ)

end A014993

/-! ## A014993.P6080153810782950057

`A014990(n+1)/A015565(n+1)*A015592(n+1)`
-/

namespace A014993.P6080153810782950057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014990 (n + 1) : ℚ) / (A015565 (n + 1) : ℚ) * (A015592 (n + 1) : ℚ)

end

end A014993.P6080153810782950057

namespace A014993

/-- `A014990(n+1)/A015565(n+1)*A015592(n+1)` -/
def P6080153810782950057.Spec : Prop :=
  ∀ n, P6080153810782950057.a n = (A014993 (n + 1) : ℚ)

end A014993

/-!
# A014994: a(n) = (1 - (-12)^n)/13.

The programs for A014994, the canonical program `A014994.P7669169134547246301` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014994 has offset 1).

The definition of A014994 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014994.anchor (n : ℕ) : (A014994 (n + 1) : ℚ) = (1 - (-12) ^ (n + 1) : ℚ) / 13` in `Proof.A014.A014994`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014994.P6687209793788545727

`ogf(1/(1+11x-12x^2))`
-/

namespace A014994.P6687209793788545727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 11, -12] n

end

end A014994.P6687209793788545727

namespace A014994

/-- `ogf(1/(1+11x-12x^2))` -/
def P6687209793788545727.Spec : Prop :=
  ∀ n, P6687209793788545727.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P7669169134547246301

`(1-(-12)^(n+1))/13`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014994

/-- `(1-(-12)^(n+1))/13` -/
def P7669169134547246301.Spec : Prop :=
  ∀ n, P7669169134547246301.a n = (A014994 (n + 1) : ℚ)

end A014994

/-! ## A014994.P758859066602270761

`∑[ogf(1/(1+12x))]`
-/

namespace A014994.P758859066602270761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 12] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014994.P758859066602270761

namespace A014994

/-- `∑[ogf(1/(1+12x))]` -/
def P758859066602270761.Spec : Prop :=
  ∀ n, P758859066602270761.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P9946561115934168896

`1-12*a(n-1)` with `a(0)=1`
-/

namespace A014994.P9946561115934168896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - 12 * a (n - 1)

end

end A014994.P9946561115934168896

namespace A014994

/-- `1-12*a(n-1)` -/
def P9946561115934168896.Spec : Prop :=
  ∀ n, P9946561115934168896.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P3548023268190003007

`a(n-1)+(-12)^n` with `a(0)=1`
-/

namespace A014994.P3548023268190003007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-12) ^ n

end

end A014994.P3548023268190003007

namespace A014994

/-- `a(n-1)+(-12)^n` -/
def P3548023268190003007.Spec : Prop :=
  ∀ n, P3548023268190003007.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P5337812170102227300

`A015609(n+1)*A033999(n)`
-/

namespace A014994.P5337812170102227300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015609 (n + 1) * A033999 n

end

end A014994.P5337812170102227300

namespace A014994

/-- `A015609(n+1)*A033999(n)` -/
def P5337812170102227300.Spec : Prop :=
  ∀ n, P5337812170102227300.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P9066086446203213822

`-∑[A001021(n)*A033999(n+1)]`
-/

namespace A014994.P9066086446203213822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001021 n * A033999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014994.P9066086446203213822

namespace A014994

/-- `-∑[A001021(n)*A033999(n+1)]` -/
def P9066086446203213822.Spec : Prop :=
  ∀ n, P9066086446203213822.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P16904007454683150149

`(A078008(n)-A001045(n))*A015609(n+1)`
-/

namespace A014994.P16904007454683150149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078008 n - A001045 n) * A015609 (n + 1)

end

end A014994.P16904007454683150149

namespace A014994

/-- `(A078008(n)-A001045(n))*A015609(n+1)` -/
def P16904007454683150149.Spec : Prop :=
  ∀ n, P16904007454683150149.a n = A014994 (n + 1)

end A014994

/-! ## A014994.P3604459993839125987

`A014983(n+1)/A015518(n+1)*A015609(n+1)`
-/

namespace A014994.P3604459993839125987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014983 (n + 1) : ℚ) / (A015518 (n + 1) : ℚ) * (A015609 (n + 1) : ℚ)

end

end A014994.P3604459993839125987

namespace A014994

/-- `A014983(n+1)/A015518(n+1)*A015609(n+1)` -/
def P3604459993839125987.Spec : Prop :=
  ∀ n, P3604459993839125987.a n = (A014994 (n + 1) : ℚ)

end A014994

/-! ## A014994.P5466377278292345555

`A014990(n+1)/A015565(n+1)*A015609(n+1)`
-/

namespace A014994.P5466377278292345555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014990 (n + 1) : ℚ) / (A015565 (n + 1) : ℚ) * (A015609 (n + 1) : ℚ)

end

end A014994.P5466377278292345555

namespace A014994

/-- `A014990(n+1)/A015565(n+1)*A015609(n+1)` -/
def P5466377278292345555.Spec : Prop :=
  ∀ n, P5466377278292345555.a n = (A014994 (n + 1) : ℚ)

end A014994

/-!
# A014995: Inverse of 986th cyclotomic polynomial.

The programs for A014995, there is no canonical definition to state claims against.
-/

/-! ## A014995.P6394824453338115397

`A014502(n)*A033999(n)`
-/

namespace A014995.P6394824453338115397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014502 n * A033999 n

end

end A014995.P6394824453338115397

/-! ## A014995.P11777582626852527449

`A015981(2*n)`
-/

namespace A014995.P11777582626852527449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015981 (2 * n)

end

end A014995.P11777582626852527449

/-! ## A014995.P18200622666934674951

`A015415(A349294(n+2))`
-/

namespace A014995.P18200622666934674951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015415 (A349294 (n + 2)).toNat

end

end A014995.P18200622666934674951

/-!
# A014996: Inverse of 987th cyclotomic polynomial.

The programs for A014996, there is no canonical definition to state claims against.
-/

/-! ## A014996.P11742941377895630206

`A015983(n)*A033999(n)`
-/

namespace A014996.P11742941377895630206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015983 n * A033999 n

end

end A014996.P11742941377895630206

/-!
# A014997: Inverse of 988th cyclotomic polynomial.

The programs for A014997, there is no canonical definition to state claims against.
-/

/-! ## A014997.P15359104349419413084

`A015985(2*n)`
-/

namespace A014997.P15359104349419413084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015985 (2 * n)

end

end A014997.P15359104349419413084

/-!
# A014998: Inverse of 989th cyclotomic polynomial.

The programs for A014998, there is no canonical definition to state claims against.
-/

/-! ## A014998.P7496252781692491536

`A015987(n)/(-1)^n`
-/

namespace A014998.P7496252781692491536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015987 n : ℚ) / ((-1) ^ n : ℚ)

end

end A014998.P7496252781692491536

/-! ## A014998.P8496842337187456517

`A015987(n)*A033999(n)`
-/

namespace A014998.P8496842337187456517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015987 n * A033999 n

end

end A014998.P8496842337187456517

/-! ## A014998.P2522408235787769429

`-(A015987(n)*A062157(3*n+2))`
-/

namespace A014998.P2522408235787769429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A015987 n * A062157 (3 * n + 2))

end

end A014998.P2522408235787769429

/-! ## A014998.P16160777490067649660

`A015987(n)*A062157(A328928(3*n+1))`
-/

namespace A014998.P16160777490067649660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015987 n * A062157 (A328928 (3 * n + 1)).toNat

end

end A014998.P16160777490067649660

/-! ## A014998.P14254851040839169992

`A015546(A325368(n+1)+A015546(n))`
-/

namespace A014998.P14254851040839169992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015546 (A325368 (n + 1) + A015546 n).toNat

end

end A014998.P14254851040839169992

/-! ## A014998.P5346068046949073452

`A014256(A109167(2*n)%A095181(n+1))`
-/

namespace A014998.P5346068046949073452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014256 (Int.tmod (A109167 (2 * n)) (A095181 (n + 1))).toNat

end

end A014998.P5346068046949073452

/-!
# A014999: Inverse of 990th cyclotomic polynomial.

The programs for A014999, there is no canonical definition to state claims against.
-/

/-! ## A014999.P10635378979408558842

`A015989(2*n)`
-/

namespace A014999.P10635378979408558842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015989 (2 * n)

end

end A014999.P10635378979408558842

/-! ## A014999.P15109389405712964849

`A014669(A004396(n))`
-/

namespace A014999.P15109389405712964849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014669 (A004396 n).toNat

end

end A014999.P15109389405712964849

/-! ## A014999.P1816333721872328126

`A015329(A004773(n))`
-/

namespace A014999.P1816333721872328126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015329 (A004773 n).toNat

end

end A014999.P1816333721872328126

/-! ## A014999.P18393329071119637617

`A015659(A093545(n))`
-/

namespace A014999.P18393329071119637617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015659 (A093545 n).toNat

end

end A014999.P18393329071119637617

/-! ## A014999.P9084005446126320508

`A010892(n)*A014504(n)`
-/

namespace A014999.P9084005446126320508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n * A014504 n

end

end A014999.P9084005446126320508

/-! ## A014999.P15231080797521290361

`A014504(n)*A033999(n)`
-/

namespace A014999.P15231080797521290361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A033999 n

end

end A014999.P15231080797521290361

/-! ## A014999.P11398560323283300985

`A014504(n)*A057079(n)`
-/

namespace A014999.P11398560323283300985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A057079 n

end

end A014999.P11398560323283300985

/-! ## A014999.P13106371570911863304

`A014504(n)*A081729(n)`
-/

namespace A014999.P13106371570911863304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A081729 n

end

end A014999.P13106371570911863304

/-! ## A014999.P6675806660448121019

`A014504(n)*A101676(n)`
-/

namespace A014999.P6675806660448121019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A101676 n

end

end A014999.P6675806660448121019

/-! ## A014999.P981057823512093254

`A014504(n)*A103368(n)`
-/

namespace A014999.P981057823512093254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A103368 n

end

end A014999.P981057823512093254

/-! ## A014999.P5903713552157088201

`A014504(n)*A117373(n)`
-/

namespace A014999.P5903713552157088201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A117373 n

end

end A014999.P5903713552157088201

/-! ## A014999.P2453271281180850493

`A014504(n)*A117378(n)`
-/

namespace A014999.P2453271281180850493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A117378 n

end

end A014999.P2453271281180850493

/-! ## A014999.P18112151536883875690

`A014504(n)*A128213(n)`
-/

namespace A014999.P18112151536883875690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A128213 n

end

end A014999.P18112151536883875690

/-! ## A014999.P9820204241081029155

`A014504(n)*A130151(n)`
-/

namespace A014999.P9820204241081029155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A130151 n

end

end A014999.P9820204241081029155

/-! ## A014999.P888179860005920931

`A014504(n)*A130806(n)`
-/

namespace A014999.P888179860005920931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A130806 n

end

end A014999.P888179860005920931

/-! ## A014999.P6471973803334969033

`A014504(n)*A130815(n)`
-/

namespace A014999.P6471973803334969033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A130815 n

end

end A014999.P6471973803334969033

/-! ## A014999.P12028704338630128181

`A014504(n)*A131017(n)`
-/

namespace A014999.P12028704338630128181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A131017 n

end

end A014999.P12028704338630128181

/-! ## A014999.P1391778959838188250

`A014504(n)*A131556(n)`
-/

namespace A014999.P1391778959838188250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A131556 n

end

end A014999.P1391778959838188250

/-! ## A014999.P9741008566826687924

`A014504(n)*A131714(n)`
-/

namespace A014999.P9741008566826687924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A131714 n

end

end A014999.P9741008566826687924

/-! ## A014999.P12935035075590480971

`A014504(n)*A132367(n)`
-/

namespace A014999.P12935035075590480971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 n * A132367 n

end

end A014999.P12935035075590480971

