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
import Seq.B000.C030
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C002
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A094000: Number of n X n (0,1)-matrices with no zero rows or columns and with all rows distinct and all columns distinct, up to permutation of rows.

The programs for A094000, there is no canonical definition to state claims against.
-/

/-! ## A094000.P17261271120996187139

`A318538(n)/n!`
-/

namespace A094000.P17261271120996187139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318538 n : ℚ) / (Nat.factorial n : ℚ)

end

end A094000.P17261271120996187139

/-! ## A094000.P14737269641341176754

`A318538(n)/A000142(n)`
-/

namespace A094000.P14737269641341176754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318538 n : ℚ) / (A000142 n : ℚ)

end

end A094000.P14737269641341176754

/-! ## A094000.P635410585245872609

`A059202(2^n-1+n)`
-/

namespace A094000.P635410585245872609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059202 ((2 ^ n : ℤ) - 1 + (n : ℤ)).toNat

end

end A094000.P635410585245872609

/-! ## A094000.P13048136160885309436

`A116527(A028310(n))+A055165(n)/n!`
-/

namespace A094000.P13048136160885309436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116527 (A028310 n).toNat : ℚ) + (A055165 n : ℚ) / (Nat.factorial n : ℚ)

end

end A094000.P13048136160885309436

/-!
# A094002: a(n+3) = 3*a(n+2) - 2*a(n+1) + 1 with a(0)=1, a(1)=5.

The programs for A094002, the canonical program `A094002.P6722636410506022236` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094002 has offset 0).

The definition of A094002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094002.P6722636410506022236

`5*2^n-(n+4)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094002

/-- `5*2^n-(n+4)` -/
def P6722636410506022236.Spec : Prop :=
  ∀ n, P6722636410506022236.a n = A094002 n

theorem P6722636410506022236.correct : P6722636410506022236.Spec := by
  intro n
  simp only [A094002]

end A094002

/-! ## A094002.P5622389299668878402

`ogf((1+x-x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A094002.P5622389299668878402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -4, 5, -2] n

end

end A094002.P5622389299668878402

namespace A094002

/-- `ogf((1+x-x^2)/(1-4x+5x^2-2x^3))` -/
def P5622389299668878402.Spec : Prop :=
  ∀ n, P5622389299668878402.a n = A094002 n

/-- Found by the tactic `generating_function`. -/
theorem P5622389299668878402.correct : P5622389299668878402.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094002, Nat.add_sub_cancel, A094002.P5622389299668878402.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094002

/-! ## A094002.P5309968748417754051

`2*a(n-1)+n+2` with `a(0)=1`
-/

namespace A094002.P5309968748417754051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + n + 2

end

end A094002.P5309968748417754051

namespace A094002

/-- `2*a(n-1)+n+2` -/
def P5309968748417754051.Spec : Prop :=
  ∀ n, (P5309968748417754051.a n : ℤ) = A094002 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5309968748417754051.correct : P5309968748417754051.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A094002, Nat.add_sub_cancel, A094002.P5309968748417754051.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A094002, Nat.add_sub_cancel, A094002.P5309968748417754051.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A094002

/-! ## A094002.P4259135126179889927

`∑[ogf((1+x-x^2)/(1-3x+2x^2))]`
-/

namespace A094002.P4259135126179889927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P4259135126179889927

namespace A094002

/-- `∑[ogf((1+x-x^2)/(1-3x+2x^2))]` -/
def P4259135126179889927.Spec : Prop :=
  ∀ n, P4259135126179889927.a n = A094002 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4259135126179889927.correct : P4259135126179889927.Spec := by
  sequence_tactic Tactics.offset_window_closers [A094002] [A094002.P4259135126179889927.f1, A094002.P4259135126179889927.a, A094002.P6722636410506022236.a] []

end A094002

/-! ## A094002.P14746884334638592953

`∑[1+2*a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A094002.P14746884334638592953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  1 + 2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P14746884334638592953

namespace A094002

/-- `∑[1+2*a(n-1)]` -/
def P14746884334638592953.Spec : Prop :=
  ∀ n, (P14746884334638592953.a n : ℤ) = A094002 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14746884334638592953.correct : P14746884334638592953.Spec := by
  sequence_tactic Tactics.offset_window_closers [A094002] [A094002.P14746884334638592953.f1, A094002.P14746884334638592953.a, A094002.P6722636410506022236.a] []

end A094002

/-! ## A094002.P7023898355857892715

`∑[or(1, 2*a(n-1))]` with `a(0)=1, a(1)=4`
-/

namespace A094002.P7023898355857892715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  Nat.lor 1 (2 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P7023898355857892715

namespace A094002

/-- `∑[or(1, 2*a(n-1))]` -/
def P7023898355857892715.Spec : Prop :=
  ∀ n, (P7023898355857892715.a n : ℤ) = A094002 n

end A094002

/-! ## A094002.P15303950766988284729

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A094002.P15303950766988284729
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P15303950766988284729

namespace A094002

/-- `∑[∑[2*a(n-1)]]` -/
def P15303950766988284729.Spec : Prop :=
  ∀ n, (P15303950766988284729.a n : ℤ) = A094002 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15303950766988284729.correct : P15303950766988284729.Spec := by
  sequence_tactic Tactics.offset_window_closers [A094002] [A094002.P15303950766988284729.f2, A094002.P15303950766988284729.f1, A094002.P15303950766988284729.a, A094002.P6722636410506022236.a] []

end A094002

/-! ## A094002.P16863250554048610092

`2*(a(n-1)+1)+n` with `a(0)=1`
-/

namespace A094002.P16863250554048610092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + 1) + n

end

end A094002.P16863250554048610092

namespace A094002

/-- `2*(a(n-1)+1)+n` -/
def P16863250554048610092.Spec : Prop :=
  ∀ n, (P16863250554048610092.a n : ℤ) = A094002 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16863250554048610092.correct : P16863250554048610092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A094002, Nat.add_sub_cancel, A094002.P16863250554048610092.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A094002, Nat.add_sub_cancel, A094002.P16863250554048610092.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A094002

/-! ## A094002.P8446179300935413883

`4-(2*(1-a(n-1))-n)` with `a(0)=1`
-/

namespace A094002.P8446179300935413883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 - (2 * (1 - a (n - 1)) - (n : ℤ))

end

end A094002.P8446179300935413883

namespace A094002

/-- `4-(2*(1-a(n-1))-n)` -/
def P8446179300935413883.Spec : Prop :=
  ∀ n, P8446179300935413883.a n = A094002 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8446179300935413883.correct : P8446179300935413883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A094002, Nat.add_sub_cancel, A094002.P8446179300935413883.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A094002, Nat.add_sub_cancel, A094002.P8446179300935413883.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A094002

/-! ## A094002.P18315378693734259430

`∑[a(n-1)+a(n-1)+1]` with `a(0)=1, a(1)=4`
-/

namespace A094002.P18315378693734259430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P18315378693734259430

namespace A094002

/-- `∑[a(n-1)+a(n-1)+1]` -/
def P18315378693734259430.Spec : Prop :=
  ∀ n, (P18315378693734259430.a n : ℤ) = A094002 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18315378693734259430.correct : P18315378693734259430.Spec := by
  sequence_tactic Tactics.offset_window_closers [A094002] [A094002.P18315378693734259430.f1, A094002.P18315378693734259430.a, A094002.P6722636410506022236.a] []

end A094002

/-! ## A094002.P9551438372816645214

`(a(n-1)+1)/(1-1/2)+n` with `a(0)=1`
-/

namespace A094002.P9551438372816645214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + 1) / (1 - (1 : ℚ) / 2) + (n : ℚ)

end

end A094002.P9551438372816645214

namespace A094002

/-- `(a(n-1)+1)/(1-1/2)+n` -/
def P9551438372816645214.Spec : Prop :=
  ∀ n, P9551438372816645214.a n = (A094002 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9551438372816645214.correct : P9551438372816645214.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A094002, Nat.add_sub_cancel, A094002.P9551438372816645214.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A094002, Nat.add_sub_cancel, A094002.P9551438372816645214.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A094002

/-! ## A094002.P15521979364164680272

`2-(a(n-1)/(1/2-1)-n)` with `a(0)=1`
-/

namespace A094002.P15521979364164680272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 - (a (n - 1) / ((1 : ℚ) / 2 - 1) - (n : ℚ))

end

end A094002.P15521979364164680272

namespace A094002

/-- `2-(a(n-1)/(1/2-1)-n)` -/
def P15521979364164680272.Spec : Prop :=
  ∀ n, P15521979364164680272.a n = (A094002 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15521979364164680272.correct : P15521979364164680272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A094002, Nat.add_sub_cancel, A094002.P15521979364164680272.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A094002, Nat.add_sub_cancel, A094002.P15521979364164680272.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A094002

/-! ## A094002.P17889828938595536024

`floor(a(n-1)+2+a(n-1)+n)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A094002.P17889828938595536024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 + (a (n - 1) + n)

end

end A094002.P17889828938595536024

namespace A094002

/-- `floor(a(n-1)+2+a(n-1)+n)` -/
def P17889828938595536024.Spec : Prop :=
  ∀ n, (P17889828938595536024.a n : ℤ) = A094002 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17889828938595536024.correct : P17889828938595536024.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A094002, Nat.add_sub_cancel, A094002.P17889828938595536024.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A094002, Nat.add_sub_cancel, A094002.P17889828938595536024.a, A094002.P6722636410506022236.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A094002

/-! ## A094002.P10622333162804564509

`a(n-1)+a(n-1)%(a(n-1)+1)+n+2` with `a(0)=1`
-/

namespace A094002.P10622333162804564509
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (n - 1) % (a (n - 1) + 1) + n + 2

end

end A094002.P10622333162804564509

namespace A094002

/-- `a(n-1)+a(n-1)%(a(n-1)+1)+n+2` -/
def P10622333162804564509.Spec : Prop :=
  ∀ n, (P10622333162804564509.a n : ℤ) = A094002 n

end A094002

/-! ## A094002.P11900443363731661387

`∑[A052549(n)]`
-/

namespace A094002.P11900443363731661387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052549 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P11900443363731661387

namespace A094002

/-- `∑[A052549(n)]` -/
def P11900443363731661387.Spec : Prop :=
  ∀ n, P11900443363731661387.a n = A094002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11900443363731661387.correct : P11900443363731661387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094002] [A094002.P11900443363731661387.f1, A094002.P11900443363731661387.a, A094002.P6722636410506022236.a] [A052549, A052549.P17972618579142578720.a]

end A094002

/-! ## A094002.P17743493930289513773

`A188589(n+1)`
-/

namespace A094002.P17743493930289513773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188589 (n + 1)

end

end A094002.P17743493930289513773

namespace A094002

/-- `A188589(n+1)` -/
def P17743493930289513773.Spec : Prop :=
  ∀ n, P17743493930289513773.a n = A094002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17743493930289513773.correct : P17743493930289513773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094002] [A094002.P17743493930289513773.a, A094002.P6722636410506022236.a] [A188589, A188589.P17840967960636408064.a]

end A094002

/-! ## A094002.P5195953764940885357

`∑[A133124(n)+n]`
-/

namespace A094002.P5195953764940885357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133124 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P5195953764940885357

namespace A094002

/-- `∑[A133124(n)+n]` -/
def P5195953764940885357.Spec : Prop :=
  ∀ n, P5195953764940885357.a n = A094002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5195953764940885357.correct : P5195953764940885357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094002] [A094002.P5195953764940885357.f1, A094002.P5195953764940885357.a, A094002.P6722636410506022236.a] [A133124, A133124.P5601932439144371696.a]

end A094002

/-! ## A094002.P18307499357976673052

`∑[A084215(n+1)-1]`
-/

namespace A094002.P18307499357976673052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094002.P18307499357976673052

namespace A094002

/-- `∑[A084215(n+1)-1]` -/
def P18307499357976673052.Spec : Prop :=
  ∀ n, P18307499357976673052.a n = A094002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18307499357976673052.correct : P18307499357976673052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094002] [A094002.P18307499357976673052.f1, A094002.P18307499357976673052.a, A094002.P6722636410506022236.a] [A084215, A084215.P17935689327445096835.a]

end A094002

/-!
# A094003: a(1) = 2, a(n+1) = (a(n)^(n+1) - 1)/(a(n) - 1).

The programs for A094003, there is no canonical definition to state claims against.
-/

/-! ## A094003.P1021769405191353442

`(1-a(n-1)^(n+1))/(1-a(n-1))` with `a(0)=2`
-/

namespace A094003.P1021769405191353442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (1 - a (n - 1) ^ (n + 1)) / (1 - a (n - 1))

end

end A094003.P1021769405191353442

/-!
# A094004: a(n) = (conjectured) length of longest string that can be generated by a starting string of 2's and 3's of length n, using the rule described in the Comments lines.

The programs for A094004, there is no canonical definition to state claims against.
-/

/-! ## A094004.P13359340560529962193

`A217208(1+n)+1+n`
-/

namespace A094004.P13359340560529962193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217208 (1 + n) + 1 + (n : ℤ)

end

end A094004.P13359340560529962193

/-! ## A094004.P13342293722562608039

`record[A217208(A133310(n))+A133310(n)]`
-/

namespace A094004.P13342293722562608039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217208 (A133310 n).toNat + A133310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094004.P13342293722562608039

/-! ## A094004.P16691168912119474201

`A217208(A077168(n))+n+1`
-/

namespace A094004.P16691168912119474201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217208 (A077168 n).toNat + (n + 1 : ℤ)

end

end A094004.P16691168912119474201

/-!
# A094005: a(n) = sum of lengths of strings that can be generated by any starting string of n 2's and 3's, using the rule described in the Comments lines.

The programs for A094005, there is no canonical definition to state claims against.
-/

/-! ## A094005.P12980665316594275689

`A216813(n+1)+(n+1)*2^(n+1)`
-/

namespace A094005.P12980665316594275689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216813 (n + 1) + ((n + 1) * 2 ^ (n + 1) : ℤ)

end

end A094005.P12980665316594275689

/-!
# A094006: a(1) = a(2) = 1; for n > 1, a(n+1) = largest integer k such that the word a(1)a(2)...a(n-1) is of the form xy^k for words x and y (where y has positive length), i.e., the maximal number of repeating blocks at the end of the sequence so far.

The programs for A094006, there is no canonical definition to state claims against.
-/

/-! ## A094006.P15755682920313821068

`gcd(A123796(A065033(n)), A335380(n))`
-/

namespace A094006.P15755682920313821068
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A123796 (A065033 n).toNat) (A335380 n)

end

end A094006.P15755682920313821068

/-! ## A094006.P3056132771910026380

`A072411(lcm(A343422(n+1), A349374(n+1)))`
-/

namespace A094006.P3056132771910026380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072411 (Int.lcm (A343422 (n + 1)) (A349374 (n + 1)))

end

end A094006.P3056132771910026380

/-! ## A094006.P16186845741336066010

`A287957(or(A191127(n+1), A284122(n+1)))`
-/

namespace A094006.P16186845741336066010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287957 (Int.lor (A191127 (n + 1)) (A284122 (n + 1))).toNat

end

end A094006.P16186845741336066010

/-! ## A094006.P1744331558140091279

`A090167(A090166(3*n+1)%A090185(n+1))`
-/

namespace A094006.P1744331558140091279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090167 (Int.tmod (A090166 (3 * n + 1)) (A090185 (n + 1))).toNat

end

end A094006.P1744331558140091279

/-! ## A094006.P17345899880923677176

`A001511(A278478(2*n+3)+A016922(n))`
-/

namespace A094006.P17345899880923677176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A278478 (2 * n + 3) + A016922 n).toNat

end

end A094006.P17345899880923677176

/-!
# A094008: Primes which are the denominators of convergents of the continued fraction expansion of e.

The programs for A094008, there is no canonical definition to state claims against.
-/

/-! ## A094008.P744385257957692283

`A113874(A094007(n+1)+1)`
-/

namespace A094008.P744385257957692283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113874 (A094007 (n + 1) + 1).toNat

end

end A094008.P744385257957692283

/-! ## A094008.P12807112929849393878

`A007677(A094007(n+1)-1)`
-/

namespace A094008.P12807112929849393878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007677 (A094007 (n + 1) - 1).toNat

end

end A094008.P12807112929849393878

/-!
# A094012: Expansion of x*(1-6*x+10*x^2)/(1-4*x+2*x^2)^2.

The programs for A094012, the canonical program `A094012.P14498792928328992451` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094012 has offset 0).

The definition of A094012 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-6x^2+10x^3)/(1-8x+20x^2-16x^3+4x^4))` (program `A094012.P14498792928328992451`, by `A094012.P14498792928328992451.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094012.P14498792928328992451

`ogf((x-6x^2+10x^3)/(1-8x+20x^2-16x^3+4x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094012

/-- `ogf((x-6x^2+10x^3)/(1-8x+20x^2-16x^3+4x^4))` -/
def P14498792928328992451.Spec : Prop :=
  ∀ n, P14498792928328992451.a n = A094012 n

theorem P14498792928328992451.correct : P14498792928328992451.Spec := by
  intro n
  simp only [A094012]

end A094012

/-! ## A094012.P16271017587979518171

`n*A006012(floor(n-atan(n)))`
-/

namespace A094012.P16271017587979518171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A006012 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A094012.P16271017587979518171

namespace A094012

/-- `n*A006012(floor(n-atan(n)))` -/
def P16271017587979518171.Spec : Prop :=
  ∀ n, P16271017587979518171.a n = A094012 n

end A094012

/-! ## A094012.P12534089673448482856

`∑{#}[n, C(n, #)*A093969(#)]`
-/

namespace A094012.P12534089673448482856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A093969 k

end

end A094012.P12534089673448482856

namespace A094012

/-- `∑{#}[n, C(n, #)*A093969(#)]` -/
def P12534089673448482856.Spec : Prop :=
  ∀ n, P12534089673448482856.a n = A094012 n

end A094012

/-! ## A094012.P8668976523649428060

`n*A062112(A004274(n))`
-/

namespace A094012.P8668976523649428060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A062112 (A004274 n).toNat

end

end A094012.P8668976523649428060

namespace A094012

/-- `n*A062112(A004274(n))` -/
def P8668976523649428060.Spec : Prop :=
  ∀ n, P8668976523649428060.a n = A094012 n

end A094012

/-! ## A094012.P14702367211360804431

`n*A006012(A289207(n))`
-/

namespace A094012.P14702367211360804431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A006012 (A289207 n).toNat

end

end A094012.P14702367211360804431

namespace A094012

/-- `n*A006012(A289207(n))` -/
def P14702367211360804431.Spec : Prop :=
  ∀ n, P14702367211360804431.a n = A094012 n

end A094012

/-! ## A094012.P18286603353030222728

`n*A006012(A004275(n)-n)`
-/

namespace A094012.P18286603353030222728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A006012 (A004275 n - (n : ℤ)).toNat

end

end A094012.P18286603353030222728

namespace A094012

/-- `n*A006012(A004275(n)-n)` -/
def P18286603353030222728.Spec : Prop :=
  ∀ n, P18286603353030222728.a n = A094012 n

end A094012

/-! ## A094012.P6848465888916339507

`n*A062112(A300576(n+1)-1)`
-/

namespace A094012.P6848465888916339507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A062112 (A300576 (n + 1) - 1).toNat

end

end A094012.P6848465888916339507

namespace A094012

/-- `n*A062112(A300576(n+1)-1)` -/
def P6848465888916339507.Spec : Prop :=
  ∀ n, P6848465888916339507.a n = A094012 n

end A094012

/-!
# A094013: Expansion of (1-4*x)/(1-4*x-4*x^2).

The programs for A094013, the canonical program `A094013.P8760296042593818597` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094013 has offset 0).

The definition of A094013 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x)/(1-4x-4x^2))` (program `A094013.P8760296042593818597`, by `A094013.P8760296042593818597.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094013.P8760296042593818597

`ogf((1-4x)/(1-4x-4x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094013

/-- `ogf((1-4x)/(1-4x-4x^2))` -/
def P8760296042593818597.Spec : Prop :=
  ∀ n, P8760296042593818597.a n = A094013 n

theorem P8760296042593818597.correct : P8760296042593818597.Spec := by
  intro n
  simp only [A094013]

end A094013

/-! ## A094013.P17491634382277338228

`4*a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A094013.P17491634382277338228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * a (n - 1) + 4 * a (n - 2)

end

end A094013.P17491634382277338228

namespace A094013

/-- `4*a(n-1)+4*a(n-2)` -/
def P17491634382277338228.Spec : Prop :=
  ∀ n, (P17491634382277338228.a n : ℤ) = A094013 n

/-- Found by the tactic `generating_function`. -/
theorem P17491634382277338228.correct : P17491634382277338228.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094013, Nat.add_sub_cancel, A094013.P17491634382277338228.a, A094013.P8760296042593818597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094013

/-! ## A094013.P15934821555345461435

`4*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A094013.P15934821555345461435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * (a (n - 1) + a (n - 2))

end

end A094013.P15934821555345461435

namespace A094013

/-- `4*(a(n-1)+a(n-2))` -/
def P15934821555345461435.Spec : Prop :=
  ∀ n, (P15934821555345461435.a n : ℤ) = A094013 n

/-- Found by the tactic `generating_function`. -/
theorem P15934821555345461435.correct : P15934821555345461435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094013, Nat.add_sub_cancel, A094013.P15934821555345461435.a, A094013.P8760296042593818597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094013

/-! ## A094013.P7210155435818367545

`4*(a(n-1)-floor(-a(n-2)))` with `a(0)=1, a(1)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A094013.P7210155435818367545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * (a (n - 1) - (-a (n - 2)))

end

end A094013.P7210155435818367545

namespace A094013

/-- `4*(a(n-1)-floor(-a(n-2)))` -/
def P7210155435818367545.Spec : Prop :=
  ∀ n, P7210155435818367545.a n = A094013 n

/-- Found by the tactic `generating_function`. -/
theorem P7210155435818367545.correct : P7210155435818367545.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094013, Nat.add_sub_cancel, A094013.P7210155435818367545.a, A094013.P8760296042593818597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094013

/-! ## A094013.P9898793596010550101

`4*(a(n-1)-ceil(-a(n-2)))` with `a(0)=1, a(1)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A094013.P9898793596010550101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * (a (n - 1) - (-a (n - 2)))

end

end A094013.P9898793596010550101

namespace A094013

/-- `4*(a(n-1)-ceil(-a(n-2)))` -/
def P9898793596010550101.Spec : Prop :=
  ∀ n, P9898793596010550101.a n = A094013 n

/-- Found by the tactic `generating_function`. -/
theorem P9898793596010550101.correct : P9898793596010550101.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094013, Nat.add_sub_cancel, A094013.P9898793596010550101.a, A094013.P8760296042593818597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094013

/-! ## A094013.P15227848796825541740

`4*(a(n-1)-round(-a(n-2)))` with `a(0)=1, a(1)=0`

`round` is left out, it is the identity on integers.
-/

namespace A094013.P15227848796825541740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * (a (n - 1) - (-a (n - 2)))

end

end A094013.P15227848796825541740

namespace A094013

/-- `4*(a(n-1)-round(-a(n-2)))` -/
def P15227848796825541740.Spec : Prop :=
  ∀ n, P15227848796825541740.a n = A094013 n

/-- Found by the tactic `generating_function`. -/
theorem P15227848796825541740.correct : P15227848796825541740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094013, Nat.add_sub_cancel, A094013.P15227848796825541740.a, A094013.P8760296042593818597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094013

/-! ## A094013.P2202721197115488012

`(a(n-1)+a(n-2))/(1/2)²` with `a(0)=1, a(1)=0`
-/

namespace A094013.P2202721197115488012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  (a (n - 1) + a (n - 2)) / ((1 : ℚ) / 2) ^ 2

end

end A094013.P2202721197115488012

namespace A094013

/-- `(a(n-1)+a(n-2))/(1/2)²` -/
def P2202721197115488012.Spec : Prop :=
  ∀ n, P2202721197115488012.a n = (A094013 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2202721197115488012.correct : P2202721197115488012.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094013, Nat.add_sub_cancel, A094013.P2202721197115488012.a, A094013.P8760296042593818597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094013

/-! ## A094013.P4512714842145512356

`4*(a(n-1)-(char[1]-a(n-2)))` with `a(0)=1, a(1)=0`
-/

namespace A094013.P4512714842145512356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * (a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2)))

end

end A094013.P4512714842145512356

namespace A094013

/-- `4*(a(n-1)-(char[1]-a(n-2)))` -/
def P4512714842145512356.Spec : Prop :=
  ∀ n, P4512714842145512356.a n = A094013 n

end A094013

/-! ## A094013.P8172248480193650232

`A057087(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A094013.P8172248480193650232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057087 (n - 1) - a (n - 1)

end

end A094013.P8172248480193650232

namespace A094013

/-- `A057087(n-1)-a(n-1)` -/
def P8172248480193650232.Spec : Prop :=
  ∀ n, P8172248480193650232.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8172248480193650232.correct : P8172248480193650232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P8172248480193650232.a, A094013.P8760296042593818597.a] [A057087, A057087.P11299298562210971782.a]

end A094013

/-! ## A094013.P8087997810255305708

`abs(A000079(n)*A176981(n))`
-/

namespace A094013.P8087997810255305708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000079 n * A176981 n|

end

end A094013.P8087997810255305708

namespace A094013

/-- `abs(A000079(n)*A176981(n))` -/
def P8087997810255305708.Spec : Prop :=
  ∀ n, P8087997810255305708.a n = A094013 n

end A094013

/-! ## A094013.P6242428406262157499

`abs(Δ[A000225(n)]*A176981(n))`
-/

namespace A094013.P6242428406262157499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) - f1 n) * A176981 n|

end

end A094013.P6242428406262157499

namespace A094013

/-- `abs(Δ[A000225(n)]*A176981(n))` -/
def P6242428406262157499.Spec : Prop :=
  ∀ n, P6242428406262157499.a n = A094013 n

end A094013

/-! ## A094013.P7109515394348870499

`A117575(2*n+1)*A215936(n+1)`
-/

namespace A094013.P7109515394348870499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117575 (2 * n + 1) * A215936 (n + 1)

end

end A094013.P7109515394348870499

namespace A094013

/-- `A117575(2*n+1)*A215936(n+1)` -/
def P7109515394348870499.Spec : Prop :=
  ∀ n, P7109515394348870499.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7109515394348870499.correct : P7109515394348870499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P7109515394348870499.a, A094013.P8760296042593818597.a] [A117575, A117575.P11814477519358667599.a, A215936, A215936.P2239609118540211987.a]

end A094013

/-! ## A094013.P6422533169051181966

`(A001333(n)-A000129(n))*A000079(n)`
-/

namespace A094013.P6422533169051181966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001333 n - A000129 n) * A000079 n

end

end A094013.P6422533169051181966

namespace A094013

/-- `(A001333(n)-A000129(n))*A000079(n)` -/
def P6422533169051181966.Spec : Prop :=
  ∀ n, P6422533169051181966.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6422533169051181966.correct : P6422533169051181966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P6422533169051181966.a, A094013.P8760296042593818597.a] [A000079, A000079.P10855139691139572931.a, A000129, A000129.P3563729298025900801.a, A001333, A001333.P7655660048620087713.a]

end A094013

/-! ## A094013.P12653056885701422824

`(A002203(n)-A000129(n+1))*A000079(n)`
-/

namespace A094013.P12653056885701422824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002203 n - A000129 (n + 1)) * A000079 n

end

end A094013.P12653056885701422824

namespace A094013

/-- `(A002203(n)-A000129(n+1))*A000079(n)` -/
def P12653056885701422824.Spec : Prop :=
  ∀ n, P12653056885701422824.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12653056885701422824.correct : P12653056885701422824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P12653056885701422824.a, A094013.P8760296042593818597.a] [A000079, A000079.P10855139691139572931.a, A000129, A000129.P3563729298025900801.a, A002203, A002203.P17775519618444720850.a]

end A094013

/-! ## A094013.P5527418502524199759

`(A000129(n+1)-A163271(n+1))*A000079(n)`
-/

namespace A094013.P5527418502524199759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000129 (n + 1) - A163271 (n + 1)) * A000079 n

end

end A094013.P5527418502524199759

namespace A094013

/-- `(A000129(n+1)-A163271(n+1))*A000079(n)` -/
def P5527418502524199759.Spec : Prop :=
  ∀ n, P5527418502524199759.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5527418502524199759.correct : P5527418502524199759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P5527418502524199759.a, A094013.P8760296042593818597.a] [A000079, A000079.P10855139691139572931.a, A000129, A000129.P3563729298025900801.a, A163271, A163271.P2867311970684229473.a]

end A094013

/-! ## A094013.P7120927214066189348

`(A002965(2*n+1)-A002965(2*n))*A011782(n+1)`
-/

namespace A094013.P7120927214066189348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002965 (2 * n + 1) - A002965 (2 * n)) * A011782 (n + 1)

end

end A094013.P7120927214066189348

namespace A094013

/-- `(A002965(2*n+1)-A002965(2*n))*A011782(n+1)` -/
def P7120927214066189348.Spec : Prop :=
  ∀ n, P7120927214066189348.a n = A094013 n

end A094013

/-! ## A094013.P7333785423567186105

`(A002965(2*n+1)-A002965(2*n))*A016116(2*n)`
-/

namespace A094013.P7333785423567186105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002965 (2 * n + 1) - A002965 (2 * n)) * A016116 (2 * n)

end

end A094013.P7333785423567186105

namespace A094013

/-- `(A002965(2*n+1)-A002965(2*n))*A016116(2*n)` -/
def P7333785423567186105.Spec : Prop :=
  ∀ n, P7333785423567186105.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7333785423567186105.correct : P7333785423567186105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P7333785423567186105.a, A094013.P8760296042593818597.a] [A002965, A002965.P15097078351005189053.a, A016116, A016116.P661627231399665482.a]

end A094013

/-! ## A094013.P17484538740739468966

`A077957(A004275(n))*A119016(A004273(n))`
-/

namespace A094013.P17484538740739468966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 (A004275 n).toNat * A119016 (A004273 n).toNat

end

end A094013.P17484538740739468966

namespace A094013

/-- `A077957(A004275(n))*A119016(A004273(n))` -/
def P17484538740739468966.Spec : Prop :=
  ∀ n, P17484538740739468966.a n = A094013 n

end A094013

/-! ## A094013.P9327836356535275988

`A057087(n)-A106568(n)`
-/

namespace A094013.P9327836356535275988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057087 n - A106568 n

end

end A094013.P9327836356535275988

namespace A094013

/-- `A057087(n)-A106568(n)` -/
def P9327836356535275988.Spec : Prop :=
  ∀ n, P9327836356535275988.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9327836356535275988.correct : P9327836356535275988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P9327836356535275988.a, A094013.P8760296042593818597.a] [A057087, A057087.P11299298562210971782.a, A106568, A106568.P15369548743874150749.a]

end A094013

/-! ## A094013.P5461455726101959619

`A170931(n)-A057087(n)`
-/

namespace A094013.P5461455726101959619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170931 n - A057087 n

end

end A094013.P5461455726101959619

namespace A094013

/-- `A170931(n)-A057087(n)` -/
def P5461455726101959619.Spec : Prop :=
  ∀ n, P5461455726101959619.a n = A094013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5461455726101959619.correct : P5461455726101959619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094013] [A094013.P5461455726101959619.a, A094013.P8760296042593818597.a] [A057087, A057087.P11299298562210971782.a, A170931, A170931.P15677339468085007475.a]

end A094013

/-!
# A094014: Expansion of (1-2*x)/(1-8*x^2).

The programs for A094014, the canonical program `A094014.P775050327425440977` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094014 has offset 0).

The definition of A094014 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-8x^2))` (program `A094014.P775050327425440977`, by `A094014.P775050327425440977.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094014.P775050327425440977

`ogf((1-2x)/(1-8x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094014

/-- `ogf((1-2x)/(1-8x^2))` -/
def P775050327425440977.Spec : Prop :=
  ∀ n, P775050327425440977.a n = A094014 n

theorem P775050327425440977.correct : P775050327425440977.Spec := by
  intro n
  simp only [A094014]

end A094014

/-! ## A094014.P5434449358276131292

`(-2)^n*A016116(n)`
-/

namespace A094014.P5434449358276131292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * A016116 n

end

end A094014.P5434449358276131292

namespace A094014

/-- `(-2)^n*A016116(n)` -/
def P5434449358276131292.Spec : Prop :=
  ∀ n, P5434449358276131292.a n = A094014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5434449358276131292.correct : P5434449358276131292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094014] [A094014.P5434449358276131292.a, A094014.P775050327425440977.a] [A016116, A016116.P661627231399665482.a]

end A094014

/-! ## A094014.P2179541885206048952

`∑{#}[n, A158020(C(n+1, 2)+#)*3^#]`
-/

namespace A094014.P2179541885206048952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A158020 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A094014.P2179541885206048952

namespace A094014

/-- `∑{#}[n, A158020(C(n+1, 2)+#)*3^#]` -/
def P2179541885206048952.Spec : Prop :=
  ∀ n, P2179541885206048952.a n = A094014 n

end A094014

/-! ## A094014.P17813050667588675203

`-∏[-((2^n)%6)]`
-/

namespace A094014.P17813050667588675203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((2 ^ n % 6 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A094014.P17813050667588675203

namespace A094014

/-- `-∏[-((2^n)%6)]` -/
def P17813050667588675203.Spec : Prop :=
  ∀ n, P17813050667588675203.a n = A094014 n

end A094014

/-! ## A094014.P7111549828571701839

`8*a(n-2)` with `a(0)=1, a(1)=-2`
-/

namespace A094014.P7111549828571701839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n a =>
  8 * a (n - 2)

end

end A094014.P7111549828571701839

namespace A094014

/-- `8*a(n-2)` -/
def P7111549828571701839.Spec : Prop :=
  ∀ n, P7111549828571701839.a n = A094014 n

/-- Found by the tactic `generating_function`. -/
theorem P7111549828571701839.correct : P7111549828571701839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094014, Nat.add_sub_cancel, A094014.P7111549828571701839.a, A094014.P775050327425440977.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094014

/-! ## A094014.P15382317943505960320

`∏[8/a(n-1)]` with `a(0)=1, a(1)=-2`
-/

namespace A094014.P15382317943505960320
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, -2] fun n f1 =>
  8 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094014.P15382317943505960320

namespace A094014

/-- `∏[8/a(n-1)]` -/
def P15382317943505960320.Spec : Prop :=
  ∀ n, P15382317943505960320.a n = (A094014 n : ℚ)

end A094014

/-! ## A094014.P7418409934171098088

`2^floor(n/2)*(-2)^n`
-/

namespace A094014.P7418409934171098088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * ((-2) ^ n : ℚ)

end

end A094014.P7418409934171098088

namespace A094014

/-- `2^floor(n/2)*(-2)^n` -/
def P7418409934171098088.Spec : Prop :=
  ∀ n, P7418409934171098088.a n = (A094014 n : ℚ)

end A094014

/-! ## A094014.P11360652382624938784

`a(n-2)/(1/2)^3` with `a(0)=1, a(1)=-2`
-/

namespace A094014.P11360652382624938784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, -2] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 3

end

end A094014.P11360652382624938784

namespace A094014

/-- `a(n-2)/(1/2)^3` -/
def P11360652382624938784.Spec : Prop :=
  ∀ n, P11360652382624938784.a n = (A094014 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11360652382624938784.correct : P11360652382624938784.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094014, Nat.add_sub_cancel, A094014.P11360652382624938784.a, A094014.P775050327425440977.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094014

/-! ## A094014.P11868047610957204333

`a(n-2)/(1/3)²-a(n-2)` with `a(0)=1, a(1)=-2`
-/

namespace A094014.P11868047610957204333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, -2] fun n a =>
  a (n - 2) / ((1 : ℚ) / 3) ^ 2 - a (n - 2)

end

end A094014.P11868047610957204333

namespace A094014

/-- `a(n-2)/(1/3)²-a(n-2)` -/
def P11868047610957204333.Spec : Prop :=
  ∀ n, P11868047610957204333.a n = (A094014 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11868047610957204333.correct : P11868047610957204333.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094014, Nat.add_sub_cancel, A094014.P11868047610957204333.a, A094014.P775050327425440977.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094014

/-! ## A094014.P15497706529446272968

`gcd(a(n-1), a(n-1))-a(n-1)-a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A094014.P15497706529446272968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.gcd (a (n - 1)) (a (n - 1)) : ℤ) - a (n - 1) - a (n - 1) - a (n - 1)

end

end A094014.P15497706529446272968

namespace A094014

/-- `gcd(a(n-1), a(n-1))-a(n-1)-a(n-1)-a(n-1)` -/
def P15497706529446272968.Spec : Prop :=
  ∀ n, P15497706529446272968.a n = A094014 n

end A094014

/-! ## A094014.P3252495387793747288

`∏[2-A168428(n)]`
-/

namespace A094014.P3252495387793747288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A168428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094014.P3252495387793747288

namespace A094014

/-- `∏[2-A168428(n)]` -/
def P3252495387793747288.Spec : Prop :=
  ∀ n, P3252495387793747288.a n = A094014 n

end A094014

/-! ## A094014.P15118133196640297364

`∏[2-A000689(2*n)]`
-/

namespace A094014.P15118133196640297364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000689 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094014.P15118133196640297364

namespace A094014

/-- `∏[2-A000689(2*n)]` -/
def P15118133196640297364.Spec : Prop :=
  ∀ n, P15118133196640297364.a n = A094014 n

end A094014

/-! ## A094014.P4630170287937664594

`∏[(2-A000032(2*n+1))%5]`
-/

namespace A094014.P4630170287937664594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 - A000032 (2 * n + 1)) 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094014.P4630170287937664594

namespace A094014

/-- `∏[(2-A000032(2*n+1))%5]` -/
def P4630170287937664594.Spec : Prop :=
  ∀ n, P4630170287937664594.a n = A094014 n

end A094014

/-! ## A094014.P9929881118785826335

`A152166(A047225(n+1))`
-/

namespace A094014.P9929881118785826335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152166 (A047225 (n + 1)).toNat

end

end A094014.P9929881118785826335

namespace A094014

/-- `A152166(A047225(n+1))` -/
def P9929881118785826335.Spec : Prop :=
  ∀ n, P9929881118785826335.a n = A094014 n

end A094014

/-! ## A094014.P1671792504853246413

`A078029(A032766(3*n))`
-/

namespace A094014.P1671792504853246413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078029 (A032766 (3 * n)).toNat

end

end A094014.P1671792504853246413

namespace A094014

/-- `A078029(A032766(3*n))` -/
def P1671792504853246413.Spec : Prop :=
  ∀ n, P1671792504853246413.a n = A094014 n

end A094014

/-! ## A094014.P11768749223603298189

`A094015(n)/A327767(n+1)`
-/

namespace A094014.P11768749223603298189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094015 n : ℚ) / (A327767 (n + 1) : ℚ)

end

end A094014.P11768749223603298189

namespace A094014

/-- `A094015(n)/A327767(n+1)` -/
def P11768749223603298189.Spec : Prop :=
  ∀ n, P11768749223603298189.a n = (A094014 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11768749223603298189.correct : P11768749223603298189.Spec := by
  sequence_tactic Tactics.window7_closers_references [A094014] [A094014.P11768749223603298189.a, A094014.P775050327425440977.a] [A094015, A094015.P9062174375745411170.a, A327767, A327767.P15532973149225480655.a]

end A094014

/-! ## A094014.P559892327791558706

`A094015(n)/(2-A010685(n))`
-/

namespace A094014.P559892327791558706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094015 n : ℚ) / (2 - A010685 n : ℚ)

end

end A094014.P559892327791558706

namespace A094014

/-- `A094015(n)/(2-A010685(n))` -/
def P559892327791558706.Spec : Prop :=
  ∀ n, P559892327791558706.a n = (A094014 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P559892327791558706.correct : P559892327791558706.Spec := by
  sequence_tactic Tactics.window7_closers_references [A094014] [A094014.P559892327791558706.a, A094014.P775050327425440977.a] [A010685, A010685.P2143068417057673313.a, A094015, A094015.P9062174375745411170.a]

end A094014

/-! ## A094014.P16117439775305464749

`A094015(n)/(2-A000034(n)²)`
-/

namespace A094014.P16117439775305464749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094015 n : ℚ) / (2 - A000034 n ^ 2 : ℚ)

end

end A094014.P16117439775305464749

namespace A094014

/-- `A094015(n)/(2-A000034(n)²)` -/
def P16117439775305464749.Spec : Prop :=
  ∀ n, P16117439775305464749.a n = (A094014 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16117439775305464749.correct : P16117439775305464749.Spec := by
  sequence_tactic Tactics.window7_closers_references [A094014] [A094014.P16117439775305464749.a, A094014.P775050327425440977.a] [A000034, A000034.P10773112074177680709.a, A094015, A094015.P9062174375745411170.a]

end A094014

/-! ## A094014.P17486199036961075754

`A060546(n+1)*A117575(2*n+1)/2`
-/

namespace A094014.P17486199036961075754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060546 (n + 1) * A117575 (2 * n + 1) : ℚ) / 2

end

end A094014.P17486199036961075754

namespace A094014

/-- `A060546(n+1)*A117575(2*n+1)/2` -/
def P17486199036961075754.Spec : Prop :=
  ∀ n, P17486199036961075754.a n = (A094014 n : ℚ)

end A094014

/-! ## A094014.P16091080583965613511

`-(∏[-(2*gcd(2, n))]/4)`
-/

namespace A094014.P16091080583965613511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(2 * Nat.gcd 2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4)

end

end A094014.P16091080583965613511

namespace A094014

/-- `-(∏[-(2*gcd(2, n))]/4)` -/
def P16091080583965613511.Spec : Prop :=
  ∀ n, P16091080583965613511.a n = (A094014 n : ℚ)

end A094014

/-!
# A094015: Expansion of (1+4*x)/(1-8*x^2).

The programs for A094015, the canonical program `A094015.P9062174375745411170` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094015 has offset 0).

The definition of A094015 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x)/(1-8x^2))` (program `A094015.P9062174375745411170`, by `A094015.P9062174375745411170.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094015.P9062174375745411170

`ogf((1+4x)/(1-8x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094015

/-- `ogf((1+4x)/(1-8x^2))` -/
def P9062174375745411170.Spec : Prop :=
  ∀ n, P9062174375745411170.a n = A094015 n

theorem P9062174375745411170.correct : P9062174375745411170.Spec := by
  intro n
  simp only [A094015]

end A094015

/-! ## A094015.P6118732970039422259

`2*8^floor((n-1)/2)*(3+(-1)^n)`
-/

namespace A094015.P6118732970039422259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (8 : ℚ) ^ (⌊((n : ℤ) - 1 : ℚ) / 2⌋ : ℤ) * (3 + (-1) ^ n : ℚ)

end

end A094015.P6118732970039422259

namespace A094015

/-- `2*8^floor((n-1)/2)*(3+(-1)^n)` -/
def P6118732970039422259.Spec : Prop :=
  ∀ n, P6118732970039422259.a n = (A094015 n : ℚ)

end A094015

/-! ## A094015.P10270168517753943319

`2^A007494(n)`
-/

namespace A094015.P10270168517753943319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A007494 n : ℤ)

end

end A094015.P10270168517753943319

namespace A094015

/-- `2^A007494(n)` -/
def P10270168517753943319.Spec : Prop :=
  ∀ n, P10270168517753943319.a n = (A094015 n : ℚ)

end A094015

/-! ## A094015.P14725455427794863851

`8^floor(n/2)*(4^n)%5`
-/

namespace A094015.P14725455427794863851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * ((4 ^ n % 5 : ℕ) : ℚ)

end

end A094015.P14725455427794863851

namespace A094015

/-- `8^floor(n/2)*(4^n)%5` -/
def P14725455427794863851.Spec : Prop :=
  ∀ n, P14725455427794863851.a n = (A094015 n : ℚ)

end A094015

/-! ## A094015.P14702686703463524345

`record[8*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A094015.P14702686703463524345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 4] fun n f1 =>
  8 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094015.P14702686703463524345

namespace A094015

/-- `record[8*T(n-1,k)]` -/
def P14702686703463524345.Spec : Prop :=
  ∀ n, (P14702686703463524345.a n : ℤ) = A094015 n

end A094015

/-! ## A094015.P1587363886393638739

`8*a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A094015.P1587363886393638739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  8 * a (n - 2)

end

end A094015.P1587363886393638739

namespace A094015

/-- `8*a(n-2)` -/
def P1587363886393638739.Spec : Prop :=
  ∀ n, (P1587363886393638739.a n : ℤ) = A094015 n

/-- Found by the tactic `generating_function`. -/
theorem P1587363886393638739.correct : P1587363886393638739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094015, Nat.add_sub_cancel, A094015.P1587363886393638739.a, A094015.P9062174375745411170.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094015

/-! ## A094015.P11408604778449885636

`record[gcd(2, n%3)^n]`
-/

namespace A094015.P11408604778449885636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n % 3) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094015.P11408604778449885636

namespace A094015

/-- `record[gcd(2, n%3)^n]` -/
def P11408604778449885636.Spec : Prop :=
  ∀ n, (P11408604778449885636.a n : ℤ) = A094015 n

end A094015

/-! ## A094015.P296747256242038756

`∏[abs(a(n-2))]` with `a(0)=1, a(1)=4, a(2)=2`
-/

namespace A094015.P296747256242038756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 2] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094015.P296747256242038756

namespace A094015

/-- `∏[abs(a(n-2))]` -/
def P296747256242038756.Spec : Prop :=
  ∀ n, (P296747256242038756.a n : ℤ) = A094015 n

end A094015

/-! ## A094015.P14676298990899473772

`∏[6-a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A094015.P14676298990899473772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  6 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094015.P14676298990899473772

namespace A094015

/-- `∏[6-a(n-1)]` -/
def P14676298990899473772.Spec : Prop :=
  ∀ n, P14676298990899473772.a n = A094015 n

end A094015

/-! ## A094015.P14841607767728138844

`2^comp[a(n-1)+3]` with `a(0)=1`
-/

namespace A094015.P14841607767728138844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A094015.P14841607767728138844

namespace A094015

/-- `2^comp[a(n-1)+3]` -/
def P14841607767728138844.Spec : Prop :=
  ∀ n, (P14841607767728138844.a n : ℤ) = A094015 n

end A094015

/-! ## A094015.P7439833942696894434

`2^∑[a(n-2)!]` with `a(0)=0, a(1)=2`
-/

namespace A094015.P7439833942696894434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Nat.factorial (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A094015.P7439833942696894434

namespace A094015

/-- `2^∑[a(n-2)!]` -/
def P7439833942696894434.Spec : Prop :=
  ∀ n, (P7439833942696894434.a n : ℤ) = A094015 n

end A094015

/-! ## A094015.P17286516136028008561

`record[2^n*(n+1)%3]`
-/

namespace A094015.P17286516136028008561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * ((n + 1) % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094015.P17286516136028008561

namespace A094015

/-- `record[2^n*(n+1)%3]` -/
def P17286516136028008561.Spec : Prop :=
  ∀ n, (P17286516136028008561.a n : ℤ) = A094015 n

end A094015

/-! ## A094015.P599241325658579356

`record[(3-gcd(3, 1-n))^n]`
-/

namespace A094015.P599241325658579356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (Int.gcd 3 (1 - (n : ℤ)) : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094015.P599241325658579356

namespace A094015

/-- `record[(3-gcd(3, 1-n))^n]` -/
def P599241325658579356.Spec : Prop :=
  ∀ n, P599241325658579356.a n = A094015 n

end A094015

/-! ## A094015.P12306073479682149254

`2^∑[3-a(n-1)]` with `a(0)=0, a(1)=2`
-/

namespace A094015.P12306073479682149254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A094015.P12306073479682149254

namespace A094015

/-- `2^∑[3-a(n-1)]` -/
def P12306073479682149254.Spec : Prop :=
  ∀ n, P12306073479682149254.a n = (A094015 n : ℚ)

end A094015

/-! ## A094015.P10104096518102624568

`a(n-2)/(1/2)^3` with `a(0)=1, a(1)=4`
-/

namespace A094015.P10104096518102624568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 3

end

end A094015.P10104096518102624568

namespace A094015

/-- `a(n-2)/(1/2)^3` -/
def P10104096518102624568.Spec : Prop :=
  ∀ n, P10104096518102624568.a n = (A094015 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10104096518102624568.correct : P10104096518102624568.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094015, Nat.add_sub_cancel, A094015.P10104096518102624568.a, A094015.P9062174375745411170.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094015

/-! ## A094015.P11032578083317681763

`record[(2/gcd(2*n+1, n+2))^n]`
-/

namespace A094015.P11032578083317681763
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 / (Nat.gcd (2 * n + 1) (n + 2) : ℚ)) ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094015.P11032578083317681763

namespace A094015

/-- `record[(2/gcd(2*n+1, n+2))^n]` -/
def P11032578083317681763.Spec : Prop :=
  ∀ n, P11032578083317681763.a n = (A094015 n : ℚ)

end A094015

/-! ## A094015.P9886125508201335863

`a(n-2)/(1/3)²-a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A094015.P9886125508201335863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) / ((1 : ℚ) / 3) ^ 2 - a (n - 2)

end

end A094015.P9886125508201335863

namespace A094015

/-- `a(n-2)/(1/3)²-a(n-2)` -/
def P9886125508201335863.Spec : Prop :=
  ∀ n, P9886125508201335863.a n = (A094015 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9886125508201335863.correct : P9886125508201335863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094015, Nat.add_sub_cancel, A094015.P9886125508201335863.a, A094015.P9062174375745411170.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094015

/-! ## A094015.P1506421861535101648

`∏[A382713(n)]`
-/

namespace A094015.P1506421861535101648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382713 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A094015.P1506421861535101648

namespace A094015

/-- `∏[A382713(n)]` -/
def P1506421861535101648.Spec : Prop :=
  ∀ n, P1506421861535101648.a n = A094015 n

end A094015

/-! ## A094015.P17663266928725398054

`A137529(2*n)`
-/

namespace A094015.P17663266928725398054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137529 (2 * n)

end

end A094015.P17663266928725398054

namespace A094015

/-- `A137529(2*n)` -/
def P17663266928725398054.Spec : Prop :=
  ∀ n, P17663266928725398054.a n = A094015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17663266928725398054.correct : P17663266928725398054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094015] [A094015.P17663266928725398054.a, A094015.P9062174375745411170.a] [A137529, A137529.P4578933752264571110.a]

end A094015

/-! ## A094015.P13075141007248114491

`A060546(3*n)`
-/

namespace A094015.P13075141007248114491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 (3 * n)

end

end A094015.P13075141007248114491

namespace A094015

/-- `A060546(3*n)` -/
def P13075141007248114491.Spec : Prop :=
  ∀ n, P13075141007248114491.a n = A094015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13075141007248114491.correct : P13075141007248114491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094015] [A094015.P13075141007248114491.a, A094015.P9062174375745411170.a] [A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A094015

/-!
# A094016: Complement of A092601.

The programs for A094016, there is no canonical definition to state claims against.
-/

/-! ## A094016.P6886954267362645300

`comp[A092601(n+1)-1]+1`
-/

namespace A094016.P6886954267362645300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092601 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A094016.P6886954267362645300

/-! ## A094016.P16626343786693479324

`lt[A247761(A336038(n+1)), n]`
-/

namespace A094016.P16626343786693479324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247761 (A336038 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A094016.P16626343786693479324

/-! ## A094016.P15342354796054655622

`lt[A097602(A336038(n+1)), A000788(n)]`
-/

namespace A094016.P15342354796054655622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097602 (A336038 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A094016.P15342354796054655622

/-! ## A094016.P11336447087537261977

`lt[A336038(n+1), A104406(A000040(n+1))]`
-/

namespace A094016.P11336447087537261977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104406 (A000040 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A094016.P11336447087537261977

/-! ## A094016.P16705749670702486618

`lt[A151920(A336038(n+1)), A005574(n+1)]`
-/

namespace A094016.P16705749670702486618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151920 (A336038 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A094016.P16705749670702486618

/-!
# A094018: Records in A092762.

The programs for A094018, there is no canonical definition to state claims against.
-/

/-! ## A094018.P6426410313664258720

`record[A092762(n+1)]`
-/

namespace A094018.P6426410313664258720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094018.P6426410313664258720

/-!
# A094019: An approximation to Prime(n) and pi(n).

The programs for A094019, there is no canonical definition to state claims against.
-/

/-! ## A094019.P8840595982913087956

`A033810(n*∑[A225852(n+1)+1]+1)`
-/

namespace A094019.P8840595982913087956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225852 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033810 ((n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) + 1).toNat

end

end A094019.P8840595982913087956

/-! ## A094019.P9336195276554566527

`∑[A078570(xor(1, A078559(n+1)))]`
-/

namespace A094019.P9336195276554566527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078570 (Int.xor 1 (A078559 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094019.P9336195276554566527

/-! ## A094019.P14696674400880223587

`∑[A254123(A204674(n))]+1`
-/

namespace A094019.P14696674400880223587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (A204674 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A094019.P14696674400880223587

/-! ## A094019.P3788362425712020979

`∑[A255825(A286640(n))+1]`
-/

namespace A094019.P3788362425712020979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255825 (A286640 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094019.P3788362425712020979

/-! ## A094019.P15329329270612761768

`A081315(A001462(A096182(2*n+1)²))`
-/

namespace A094019.P15329329270612761768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081315 (A001462 (A096182 (2 * n + 1) ^ 2).toNat).toNat

end

end A094019.P15329329270612761768

/-!
# A094020: Least k <= n such that n*bigomega(k) = k*bigomega(n), where bigomega(n) = the number of prime divisors of n (counted with multiplicity) A001222.

The programs for A094020, there is no canonical definition to state claims against.
-/

/-! ## A094020.P7237648114075977871

`gcd(n+1, ∑[n]*A065195(n+1))`
-/

namespace A094020.P7237648114075977871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A065195 (n + 1))

end

end A094020.P7237648114075977871

/-! ## A094020.P11053651518387815386

`(n+1)/A014709(A005822(n))`
-/

namespace A094020.P11053651518387815386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A014709 (A005822 n).toNat : ℚ)

end

end A094020.P11053651518387815386

/-! ## A094020.P7677149834128122172

`(n+1)/A281012(A318651(n+1))`
-/

namespace A094020.P7677149834128122172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A281012 (A318651 (n + 1)).toNat : ℚ)

end

end A094020.P7677149834128122172

/-! ## A094020.P17838411770131397081

`(n+1)/A361633(A306719(n+1))`
-/

namespace A094020.P17838411770131397081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A361633 (A306719 (n + 1)).toNat : ℚ)

end

end A094020.P17838411770131397081

/-! ## A094020.P3533491474845758054

`(n+1)/A270641(A105608(n+3))`
-/

namespace A094020.P3533491474845758054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A270641 (A105608 (n + 3)).toNat : ℚ)

end

end A094020.P3533491474845758054

/-!
# A094021: Triangle read by rows: T(n,k) is the number of noncrossing forests with n vertices and k components (1<=k<=n).

The programs for A094021, the canonical program `A094021.P14788715465177345371` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094021 has offset 1).

The definition of A094021 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6670 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094021.P14788715465177345371

`A094040(A038722(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094021

/-- `A094040(A038722(n+1))` -/
def P14788715465177345371.Spec : Prop :=
  ∀ n, P14788715465177345371.a n = A094021 (n + 1)

theorem P14788715465177345371.correct : P14788715465177345371.Spec := by
  intro n
  simp only [A094021, Nat.add_sub_cancel]

end A094021

/-!
# A094022: Expansion of eta(q^2) * eta(q^30) / (eta(q^3) * eta(q^5)) in powers of q.

The programs for A094022, there is no canonical definition to state claims against.
-/

/-! ## A094022.P12458307132064870905

`(-1)^n*A145785(n+1)`
-/

namespace A094022.P12458307132064870905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A145785 (n + 1)

end

end A094022.P12458307132064870905

/-! ## A094022.P1622399856458911903

`A145785(n+1)/A033999(n)`
-/

namespace A094022.P1622399856458911903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145785 (n + 1) : ℚ) / (A033999 n : ℚ)

end

end A094022.P1622399856458911903

/-! ## A094022.P8455028883559553227

`2*A123632(n+1)-A123630(n+1)`
-/

namespace A094022.P8455028883559553227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123632 (n + 1) - A123630 (n + 1)

end

end A094022.P8455028883559553227

/-! ## A094022.P5509828755739859786

`A123632(n+1)+A123632(n+1)-A094023(n+1)`
-/

namespace A094022.P5509828755739859786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123632 (n + 1) + (A123632 (n + 1) - A094023 (n + 1))

end

end A094022.P5509828755739859786

/-! ## A094022.P13953009411146315912

`A131794(2*(n+1))`
-/

namespace A094022.P13953009411146315912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131794 (2 * (n + 1))

end

end A094022.P13953009411146315912

/-! ## A094022.P12589231329164878955

`-A131797(2*(n+1))`
-/

namespace A094022.P12589231329164878955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A131797 (2 * (n + 1))

end

end A094022.P12589231329164878955

/-! ## A094022.P13786259808514285703

`-A145726(2*(n+1))`
-/

namespace A094022.P13786259808514285703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A145726 (2 * (n + 1))

end

end A094022.P13786259808514285703

/-! ## A094022.P11966915434729366028

`A143752(2*(n+1))-2*A257632(n+1)`
-/

namespace A094022.P11966915434729366028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143752 (2 * (n + 1)) - 2 * A257632 (n + 1)

end

end A094022.P11966915434729366028

/-!
# A094023: Expansion of eta(q^6) * eta(q^10) / (eta(q) * eta(q^15)) in powers of q.

The programs for A094023, there is no canonical definition to state claims against.
-/

/-! ## A094023.P17616105090647519077

`abs(A145728(n))`
-/

namespace A094023.P17616105090647519077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A145728 n|

end

end A094023.P17616105090647519077

/-! ## A094023.P13445466296188894542

`ceil(A103259(n)/2)`
-/

namespace A094023.P13445466296188894542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A103259 n : ℚ) / 2⌉

end

end A094023.P13445466296188894542

/-! ## A094023.P17720849873141347888

`A123630(A028310(n))`
-/

namespace A094023.P17720849873141347888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123630 (A028310 n).toNat

end

end A094023.P17720849873141347888

/-! ## A094023.P2543000253397498104

`A033999(n)*A145728(n)`
-/

namespace A094023.P2543000253397498104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A145728 n

end

end A094023.P2543000253397498104

/-! ## A094023.P6448474915634406782

`A103259(n)/A040000(n)`
-/

namespace A094023.P6448474915634406782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103259 n : ℚ) / (A040000 n : ℚ)

end

end A094023.P6448474915634406782

/-! ## A094023.P8421982461444635223

`gcd(A000038(n), A145728(n))`
-/

namespace A094023.P8421982461444635223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A145728 n)

end

end A094023.P8421982461444635223

/-! ## A094023.P15008610689728517878

`lcm(A020985(n), A145728(n))`
-/

namespace A094023.P15008610689728517878
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A145728 n)

end

end A094023.P15008610689728517878

/-! ## A094023.P4412401795230246108

`A123630(n+1)/A145786(n+1)*A145728(n)`
-/

namespace A094023.P4412401795230246108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123630 (n + 1) : ℚ) / (A145786 (n + 1) : ℚ) * (A145728 n : ℚ)

end

end A094023.P4412401795230246108

/-! ## A094023.P13629357630251649579

`A145933(2*n)`
-/

namespace A094023.P13629357630251649579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145933 (2 * n)

end

end A094023.P13629357630251649579

/-! ## A094023.P11540570120151868944

`A143752(A028310(2*n))`
-/

namespace A094023.P11540570120151868944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143752 (A028310 (2 * n)).toNat

end

end A094023.P11540570120151868944

/-!
# A094024: Alternating 1 with one less than the powers of 2.

The programs for A094024, the canonical program `A094024.P11019212625529605167` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094024 has offset 0).

The definition of A094024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094024.P10180462950209618393

`ogf((1+2x)/(1+x-2x^2-2x^3))`
-/

namespace A094024.P10180462950209618393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, 1, -2, -2] n

end

end A094024.P10180462950209618393

namespace A094024

/-- `ogf((1+2x)/(1+x-2x^2-2x^3))` -/
def P10180462950209618393.Spec : Prop :=
  ∀ n, P10180462950209618393.a n = A094024 n

end A094024

/-! ## A094024.P11019212625529605167

`(1-(-1)^n)*2^floor(n/2)+(-1)^n`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094024

/-- `(1-(-1)^n)*2^floor(n/2)+(-1)^n` -/
def P11019212625529605167.Spec : Prop :=
  ∀ n, P11019212625529605167.a n = (A094024 n : ℚ)

end A094024

/-! ## A094024.P14959835896801745412

`abs(∑[-∏[gcd(2, n)-3]])`
-/

namespace A094024.P14959835896801745412
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A094024.P14959835896801745412

namespace A094024

/-- `abs(∑[-∏[gcd(2, n)-3]])` -/
def P14959835896801745412.Spec : Prop :=
  ∀ n, P14959835896801745412.a n = A094024 n

end A094024

/-! ## A094024.P8274486779181968643

`2*a(n-2)-(-1)^n` with `a(0)=1, a(1)=1`
-/

namespace A094024.P8274486779181968643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * a (n - 2) - (-1) ^ n

end

end A094024.P8274486779181968643

namespace A094024

/-- `2*a(n-2)-(-1)^n` -/
def P8274486779181968643.Spec : Prop :=
  ∀ n, P8274486779181968643.a n = A094024 n

end A094024

/-! ## A094024.P2283060193926798663

`lcm(2, a(n-2))-(-1)^n` with `a(0)=1, a(1)=1`
-/

namespace A094024.P2283060193926798663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Int.lcm 2 (a (n - 2)) : ℤ) - (-1) ^ n

end

end A094024.P2283060193926798663

namespace A094024

/-- `lcm(2, a(n-2))-(-1)^n` -/
def P2283060193926798663.Spec : Prop :=
  ∀ n, P2283060193926798663.a n = A094024 n

end A094024

/-! ## A094024.P6153312985114102869

`∑{#}[floor(n/2), (1-(-1)^n)^#]`
-/

namespace A094024.P6153312985114102869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (1 - (-1) ^ n) ^ k

end

end A094024.P6153312985114102869

namespace A094024

/-- `∑{#}[floor(n/2), (1-(-1)^n)^#]` -/
def P6153312985114102869.Spec : Prop :=
  ∀ n, P6153312985114102869.a n = A094024 n

end A094024

/-! ## A094024.P10382701951114838739

`∏[3-a(n-1)]-a(n-1)` with `a(0)=1`
-/

namespace A094024.P10382701951114838739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A094024.P10382701951114838739

namespace A094024

/-- `∏[3-a(n-1)]-a(n-1)` -/
def P10382701951114838739.Spec : Prop :=
  ∀ n, P10382701951114838739.a n = A094024 n

end A094024

/-! ## A094024.P7800542127588824358

`2^floor(∑[n]/n)-a(n-1)` with `a(0)=1`
-/

namespace A094024.P7800542127588824358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 : ℚ) ^ (⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n : ℚ)⌋ : ℤ) - a (n - 1)

end

end A094024.P7800542127588824358

namespace A094024

/-- `2^floor(∑[n]/n)-a(n-1)` -/
def P7800542127588824358.Spec : Prop :=
  ∀ n, P7800542127588824358.a n = (A094024 n : ℚ)

end A094024

/-! ## A094024.P13365996336482242229

`2*(a(n-2)+n%2)-1` with `a(0)=1, a(1)=1`
-/

namespace A094024.P13365996336482242229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * (a (n - 2) + ((n % 2 : ℕ) : ℤ)) - 1

end

end A094024.P13365996336482242229

namespace A094024

/-- `2*(a(n-2)+n%2)-1` -/
def P13365996336482242229.Spec : Prop :=
  ∀ n, P13365996336482242229.a n = A094024 n

end A094024

/-! ## A094024.P5862890668746791024

`floor(a(n-2)+(a(n-2)+1)/a(n-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A094024.P5862890668746791024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  ⌊(a (n - 2) : ℚ) + (a (n - 2) + 1 : ℚ) / (a (n - 1) : ℚ)⌋

end

end A094024.P5862890668746791024

namespace A094024

/-- `floor(a(n-2)+(a(n-2)+1)/a(n-1))` -/
def P5862890668746791024.Spec : Prop :=
  ∀ n, P5862890668746791024.a n = A094024 n

end A094024

/-! ## A094024.P127080410614998

`abs(∑[A152166(n)])`
-/

namespace A094024.P127080410614998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A094024.P127080410614998

namespace A094024

/-- `abs(∑[A152166(n)])` -/
def P127080410614998.Spec : Prop :=
  ∀ n, P127080410614998.a n = A094024 n

end A094024

/-! ## A094024.P6362773086977641363

`A052551(n*and(1, n))`
-/

namespace A094024.P6362773086977641363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 (n * Nat.land 1 n)

end

end A094024.P6362773086977641363

namespace A094024

/-- `A052551(n*and(1, n))` -/
def P6362773086977641363.Spec : Prop :=
  ∀ n, P6362773086977641363.a n = A094024 n

end A094024

/-! ## A094024.P9158082953512321144

`abs(1-A077957(n+1))`
-/

namespace A094024.P9158082953512321144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A077957 (n + 1)|

end

end A094024.P9158082953512321144

namespace A094024

/-- `abs(1-A077957(n+1))` -/
def P9158082953512321144.Spec : Prop :=
  ∀ n, P9158082953512321144.a n = A094024 n

end A094024

/-! ## A094024.P13090371498066616006

`abs(2-A052552(n+1))`
-/

namespace A094024.P13090371498066616006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A052552 (n + 1)|

end

end A094024.P13090371498066616006

namespace A094024

/-- `abs(2-A052552(n+1))` -/
def P13090371498066616006.Spec : Prop :=
  ∀ n, P13090371498066616006.a n = A094024 n

end A094024

/-! ## A094024.P8273132531535817380

`abs(1-A131575(n+2))`
-/

namespace A094024.P8273132531535817380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A131575 (n + 2)|

end

end A094024.P8273132531535817380

namespace A094024

/-- `abs(1-A131575(n+2))` -/
def P8273132531535817380.Spec : Prop :=
  ∀ n, P8273132531535817380.a n = A094024 n

end A094024

/-! ## A094024.P11330293858846202592

`abs(1-2*A131575(n))`
-/

namespace A094024.P11330293858846202592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - 2 * A131575 n|

end

end A094024.P11330293858846202592

namespace A094024

/-- `abs(1-2*A131575(n))` -/
def P11330293858846202592.Spec : Prop :=
  ∀ n, P11330293858846202592.a n = A094024 n

end A094024

/-! ## A094024.P7541317784426608561

`abs(1-abs(Δ[A077953(n)]))`
-/

namespace A094024.P7541317784426608561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - |f1 (n + 1) - f1 n|)|

end

end A094024.P7541317784426608561

namespace A094024

/-- `abs(1-abs(Δ[A077953(n)]))` -/
def P7541317784426608561.Spec : Prop :=
  ∀ n, P7541317784426608561.a n = A094024 n

end A094024

/-! ## A094024.P17083341578817598480

`A000225(A152271(n))`
-/

namespace A094024.P17083341578817598480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A152271 n).toNat

end

end A094024.P17083341578817598480

namespace A094024

/-- `A000225(A152271(n))` -/
def P17083341578817598480.Spec : Prop :=
  ∀ n, P17083341578817598480.a n = A094024 n

end A094024

/-! ## A094024.P11098235906598518439

`A056007(A124625(n))`
-/

namespace A094024.P11098235906598518439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056007 (A124625 n).toNat

end

end A094024.P11098235906598518439

namespace A094024

/-- `A056007(A124625(n))` -/
def P11098235906598518439.Spec : Prop :=
  ∀ n, P11098235906598518439.a n = A094024 n

end A094024

/-! ## A094024.P3996429649511048664

`A323173(A130008(n))`
-/

namespace A094024.P3996429649511048664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323173 (A130008 n).toNat

end

end A094024.P3996429649511048664

namespace A094024

/-- `A323173(A130008(n))` -/
def P3996429649511048664.Spec : Prop :=
  ∀ n, P3996429649511048664.a n = A094024 n

end A094024

/-!
# A094025: Expansion of (1+3x)/((1-x^2)(1-3x^2)).

The programs for A094025, the canonical program `A094025.P4926854721233051331` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094025 has offset 0).

The definition of A094025 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x)/(1-4x^2+3x^4))` (program `A094025.P4926854721233051331`, by `A094025.P4926854721233051331.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094025.P4926854721233051331

`ogf((1+3x)/(1-4x^2+3x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094025

/-- `ogf((1+3x)/(1-4x^2+3x^4))` -/
def P4926854721233051331.Spec : Prop :=
  ∀ n, P4926854721233051331.a n = A094025 n

theorem P4926854721233051331.correct : P4926854721233051331.Spec := by
  intro n
  simp only [A094025]

end A094025

/-! ## A094025.P1832247547136000823

`4*a(n-2)-3*a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=12`
-/

namespace A094025.P1832247547136000823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4, 12] fun n a =>
  4 * a (n - 2) - 3 * a (n - 4)

end

end A094025.P1832247547136000823

namespace A094025

/-- `4*a(n-2)-3*a(n-4)` -/
def P1832247547136000823.Spec : Prop :=
  ∀ n, P1832247547136000823.a n = A094025 n

/-- Found by the tactic `generating_function`. -/
theorem P1832247547136000823.correct : P1832247547136000823.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094025, Nat.add_sub_cancel, A094025.P1832247547136000823.a, A094025.P4926854721233051331.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094025

/-! ## A094025.P4182045331693794085

`lcm(3, a(n-1))+log2(gcd(2, n))` with `a(0)=1`
-/

namespace A094025.P4182045331693794085
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 3 (SequenceMachineLib.roundAway (a (n - 1))) : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

end

end A094025.P4182045331693794085

namespace A094025

/-- `lcm(3, a(n-1))+log2(gcd(2, n))` -/
def P4182045331693794085.Spec : Prop :=
  ∀ n, P4182045331693794085.a n = (A094025 n : ℝ)

end A094025

/-! ## A094025.P958046325833742189

`3^ceil(n/2)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A094025.P958046325833742189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (3 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ) + a (n - 2)

end

end A094025.P958046325833742189

namespace A094025

/-- `3^ceil(n/2)+a(n-2)` -/
def P958046325833742189.Spec : Prop :=
  ∀ n, P958046325833742189.a n = (A094025 n : ℚ)

end A094025

/-! ## A094025.P8452498683471941988

`a(n%2)+3*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A094025.P8452498683471941988
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n % 2) + 3 * a (n - 2)

end

end A094025.P8452498683471941988

namespace A094025

/-- `a(n%2)+3*a(n-2)` -/
def P8452498683471941988.Spec : Prop :=
  ∀ n, (P8452498683471941988.a n : ℤ) = A094025 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8452498683471941988.correct : P8452498683471941988.Spec := by
  sequence_tactic Tactics.keepers_merged [A094025] [A094025.P8452498683471941988.a, A094025.P4926854721233051331.a] []

end A094025

/-! ## A094025.P4363491833501680648

`a(and(1, n))+3*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A094025.P4363491833501680648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (Nat.land 1 n) + 3 * a (n - 2)

end

end A094025.P4363491833501680648

namespace A094025

/-- `a(and(1, n))+3*a(n-2)` -/
def P4363491833501680648.Spec : Prop :=
  ∀ n, (P4363491833501680648.a n : ℤ) = A094025 n

end A094025

/-! ## A094025.P4428686359333688526

`∑[∏[3/a(n-1)]-a(n-1)]` with `a(0)=1`
-/

namespace A094025.P4428686359333688526
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  3 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ∏ j ∈ Finset.range (n + 1), f2 j - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094025.P4428686359333688526

namespace A094025

/-- `∑[∏[3/a(n-1)]-a(n-1)]` -/
def P4428686359333688526.Spec : Prop :=
  ∀ n, P4428686359333688526.a n = (A094025 n : ℚ)

end A094025

/-! ## A094025.P8069764033670688514

`a(n-2)+3^floor((n+1)/2)` with `a(0)=1, a(1)=3`
-/

namespace A094025.P8069764033670688514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + (3 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ)

end

end A094025.P8069764033670688514

namespace A094025

/-- `a(n-2)+3^floor((n+1)/2)` -/
def P8069764033670688514.Spec : Prop :=
  ∀ n, P8069764033670688514.a n = (A094025 n : ℚ)

end A094025

/-! ## A094025.P5657520964297807927

`gcd(3, a(n-2))+3*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A094025.P5657520964297807927
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.gcd 3 (a (n - 2)) + 3 * a (n - 2)

end

end A094025.P5657520964297807927

namespace A094025

/-- `gcd(3, a(n-2))+3*a(n-2)` -/
def P5657520964297807927.Spec : Prop :=
  ∀ n, (P5657520964297807927.a n : ℤ) = A094025 n

end A094025

/-! ## A094025.P13050115300130438192

`char[2*n]+∑[A254006(n+1)]`
-/

namespace A094025.P13050115300130438192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A094025.P13050115300130438192

namespace A094025

/-- `char[2*n]+∑[A254006(n+1)]` -/
def P13050115300130438192.Spec : Prop :=
  ∀ n, P13050115300130438192.a n = A094025 n

end A094025

/-! ## A094025.P8416359548107668058

`A010684(n)*A052993(n)`
-/

namespace A094025.P8416359548107668058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A052993 n

end

end A094025.P8416359548107668058

namespace A094025

/-- `A010684(n)*A052993(n)` -/
def P8416359548107668058.Spec : Prop :=
  ∀ n, P8416359548107668058.a n = A094025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8416359548107668058.correct : P8416359548107668058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094025] [A094025.P8416359548107668058.a, A094025.P4926854721233051331.a] [A010684, A010684.P11440423886746696901.a, A052993, A052993.P1360707438407566205.a]

end A094025

/-! ## A094025.P13444973378411984392

`∑[A254006(n+1)+A057077(2*n)]`
-/

namespace A094025.P13444973378411984392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 (n + 1) + A057077 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094025.P13444973378411984392

namespace A094025

/-- `∑[A254006(n+1)+A057077(2*n)]` -/
def P13444973378411984392.Spec : Prop :=
  ∀ n, P13444973378411984392.a n = A094025 n

end A094025

/-! ## A094025.P12159693971978739025

`∪[A003462(n+1), A024023(n+1)+A003462(n+1)]`
-/

namespace A094025.P12159693971978739025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 (n + 1) + A003462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A094025.P12159693971978739025

namespace A094025

/-- `∪[A003462(n+1), A024023(n+1)+A003462(n+1)]` -/
def P12159693971978739025.Spec : Prop :=
  ∀ n, (P12159693971978739025.a n : ℤ) = A094025 n

end A094025

/-! ## A094025.P15815068450938505314

`∪[A003462(n+1), A103453(n+1)+A003462(n+1)]`
-/

namespace A094025.P15815068450938505314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103453 (n + 1) + A003462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A094025.P15815068450938505314

namespace A094025

/-- `∪[A003462(n+1), A103453(n+1)+A003462(n+1)]` -/
def P15815068450938505314.Spec : Prop :=
  ∀ n, (P15815068450938505314.a n : ℤ) = A094025 n

end A094025

/-! ## A094025.P13149444007699754832

`Δ[A048328(n+2)]-1`
-/

namespace A094025.P13149444007699754832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048328 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A094025.P13149444007699754832

namespace A094025

/-- `Δ[A048328(n+2)]-1` -/
def P13149444007699754832.Spec : Prop :=
  ∀ n, P13149444007699754832.a n = A094025 n

end A094025

/-! ## A094025.P4566821089881370927

`A048328(n+1)/A068911(n+1)*A117855(n+2)`
-/

namespace A094025.P4566821089881370927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048328 (n + 1) : ℚ) / (A068911 (n + 1) : ℚ) * (A117855 (n + 2) : ℚ)

end

end A094025.P4566821089881370927

namespace A094025

/-- `A048328(n+1)/A068911(n+1)*A117855(n+2)` -/
def P4566821089881370927.Spec : Prop :=
  ∀ n, P4566821089881370927.a n = (A094025 n : ℚ)

end A094025

/-! ## A094025.P1052990104489672464

`A309758(A117142(n+1))`
-/

namespace A094025.P1052990104489672464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309758 (A117142 (n + 1)).toNat

end

end A094025.P1052990104489672464

namespace A094025

/-- `A309758(A117142(n+1))` -/
def P1052990104489672464.Spec : Prop :=
  ∀ n, P1052990104489672464.a n = A094025 n

end A094025

/-! ## A094025.P17152453280422107166

`A167993(n+2)/A108411(n)`
-/

namespace A094025.P17152453280422107166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167993 (n + 2) : ℚ) / (A108411 n : ℚ)

end

end A094025.P17152453280422107166

namespace A094025

/-- `A167993(n+2)/A108411(n)` -/
def P17152453280422107166.Spec : Prop :=
  ∀ n, P17152453280422107166.a n = (A094025 n : ℚ)

end A094025

/-! ## A094025.P9587694906170338584

`A032086(n+2)/A056449(n+1)`
-/

namespace A094025.P9587694906170338584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032086 (n + 2) : ℚ) / (A056449 (n + 1) : ℚ)

end

end A094025.P9587694906170338584

namespace A094025

/-- `A032086(n+2)/A056449(n+1)` -/
def P9587694906170338584.Spec : Prop :=
  ∀ n, P9587694906170338584.a n = (A094025 n : ℚ)

end A094025

/-! ## A094025.P11652965309955770717

`A242278(n+2)/(A056449(n+1)+A056449(n+1))`
-/

namespace A094025.P11652965309955770717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A242278 (n + 2) : ℚ) / (A056449 (n + 1) + A056449 (n + 1) : ℚ)

end

end A094025.P11652965309955770717

namespace A094025

/-- `A242278(n+2)/(A056449(n+1)+A056449(n+1))` -/
def P11652965309955770717.Spec : Prop :=
  ∀ n, P11652965309955770717.a n = (A094025 n : ℚ)

end A094025

/-!
# A094026: Expansion of x(1+10x)/((1-x^2)(1-10x^2)).

The programs for A094026, the canonical program `A094026.P7000163558214623276` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094026 has offset 0).

The definition of A094026 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+10x^2)/(1-11x^2+10x^4))` (program `A094026.P7000163558214623276`, by `A094026.P7000163558214623276.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094026.P7000163558214623276

`ogf((x+10x^2)/(1-11x^2+10x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094026

/-- `ogf((x+10x^2)/(1-11x^2+10x^4))` -/
def P7000163558214623276.Spec : Prop :=
  ∀ n, P7000163558214623276.a n = A094026 n

theorem P7000163558214623276.correct : P7000163558214623276.Spec := by
  intro n
  simp only [A094026]

end A094026

/-! ## A094026.P14001915206747613465

`lcm(10, a(n-1))+1-char[2*n]` with `a(0)=0`
-/

namespace A094026.P14001915206747613465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Int.lcm 10 (a (n - 1)) + 1 : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A094026.P14001915206747613465

namespace A094026

/-- `lcm(10, a(n-1))+1-char[2*n]` -/
def P14001915206747613465.Spec : Prop :=
  ∀ n, P14001915206747613465.a n = A094026 n

end A094026

/-! ## A094026.P17161043306626813978

`∑[10*a(n-2)]-a(n-1)` with `a(0)=0, a(1)=1, a(2)=10`
-/

namespace A094026.P17161043306626813978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 10] fun n f1 =>
  10 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 10] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A094026.P17161043306626813978

namespace A094026

/-- `∑[10*a(n-2)]-a(n-1)` -/
def P17161043306626813978.Spec : Prop :=
  ∀ n, P17161043306626813978.a n = A094026 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17161043306626813978.correct : P17161043306626813978.Spec := by
  sequence_tactic Tactics.keepers_merged [A094026] [A094026.P17161043306626813978.f1, A094026.P17161043306626813978.a, A094026.P7000163558214623276.a] []

end A094026

/-! ## A094026.P4207994787846508448

`floor(A322925(n+1)/2)`
-/

namespace A094026.P4207994787846508448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A322925 (n + 1) : ℚ) / 2⌋

end

end A094026.P4207994787846508448

namespace A094026

/-- `floor(A322925(n+1)/2)` -/
def P4207994787846508448.Spec : Prop :=
  ∀ n, P4207994787846508448.a n = A094026 n

end A094026

/-! ## A094026.P5719669631262003143

`A289404(n)-char[2*n]`
-/

namespace A094026.P5719669631262003143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289404 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A094026.P5719669631262003143

namespace A094026

/-- `A289404(n)-char[2*n]` -/
def P5719669631262003143.Spec : Prop :=
  ∀ n, P5719669631262003143.a n = A094026 n

end A094026

/-! ## A094026.P5313053281337421616

`A094623(n)-a(n-1)` with `a(0)=0`
-/

namespace A094026.P5313053281337421616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A094623 n - a (n - 1)

end

end A094026.P5313053281337421616

namespace A094026

/-- `A094623(n)-a(n-1)` -/
def P5313053281337421616.Spec : Prop :=
  ∀ n, P5313053281337421616.a n = A094026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5313053281337421616.correct : P5313053281337421616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094026] [A094026.P5313053281337421616.a, A094026.P7000163558214623276.a] [A094623, A094623.P2037162008774180191.a]

end A094026

/-! ## A094026.P5600871347920383011

`A002275(∑[char[2*n]])-char[2*n]`
-/

namespace A094026.P5600871347920383011
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (∑ j ∈ Finset.range (n + 1), f1 j) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A094026.P5600871347920383011

namespace A094026

/-- `A002275(∑[char[2*n]])-char[2*n]` -/
def P5600871347920383011.Spec : Prop :=
  ∀ n, P5600871347920383011.a n = A094026 n

end A094026

/-! ## A094026.P5500607860665303346

`xor(A059841(n), A289404(n))`
-/

namespace A094026.P5500607860665303346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A059841 n) (A289404 n)

end

end A094026.P5500607860665303346

namespace A094026

/-- `xor(A059841(n), A289404(n))` -/
def P5500607860665303346.Spec : Prop :=
  ∀ n, P5500607860665303346.a n = A094026 n

end A094026

/-! ## A094026.P3980962035147940378

`xor(A266070(n), A285612(n))`
-/

namespace A094026.P3980962035147940378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A266070 n) (A285612 n)

end

end A094026.P3980962035147940378

namespace A094026

/-- `xor(A266070(n), A285612(n))` -/
def P3980962035147940378.Spec : Prop :=
  ∀ n, P3980962035147940378.a n = A094026 n

end A094026

/-! ## A094026.P25234317126890897

`A328332(n)%A173712(n+1)`
-/

namespace A094026.P25234317126890897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328332 n) (A173712 (n + 1))

end

end A094026.P25234317126890897

namespace A094026

/-- `A328332(n)%A173712(n+1)` -/
def P25234317126890897.Spec : Prop :=
  ∀ n, P25234317126890897.a n = A094026 n

end A094026

/-! ## A094026.P18160403736073150226

`A027828(A056020(n+1)+1)-1`
-/

namespace A094026.P18160403736073150226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027828 (A056020 (n + 1) + 1).toNat - 1

end

end A094026.P18160403736073150226

namespace A094026

/-- `A027828(A056020(n+1)+1)-1` -/
def P18160403736073150226.Spec : Prop :=
  ∀ n, P18160403736073150226.a n = A094026 n

end A094026

/-! ## A094026.P5123095445228952977

`A027828(A125758(n+1)+2)-1`
-/

namespace A094026.P5123095445228952977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027828 (A125758 (n + 1) + 2).toNat - 1

end

end A094026.P5123095445228952977

namespace A094026

/-- `A027828(A125758(n+1)+2)-1` -/
def P5123095445228952977.Spec : Prop :=
  ∀ n, P5123095445228952977.a n = A094026 n

end A094026

/-! ## A094026.P13082875403862494158

`A305753(n+3)-abs(A280193(n+2))`
-/

namespace A094026.P13082875403862494158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305753 (n + 3) - |A280193 (n + 2)|

end

end A094026.P13082875403862494158

namespace A094026

/-- `A305753(n+3)-abs(A280193(n+2))` -/
def P13082875403862494158.Spec : Prop :=
  ∀ n, P13082875403862494158.a n = A094026 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13082875403862494158.correct : P13082875403862494158.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A094026] [A094026.P13082875403862494158.a, A094026.P7000163558214623276.a] [A280193, A280193.P18260406305001419357.a, A305753, A305753.P7675791117896993034.a]

end A094026

/-! ## A094026.P15443327988670029390

`A000042(A008619(n))-A059841(n)`
-/

namespace A094026.P15443327988670029390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A008619 n).toNat - A059841 n

end

end A094026.P15443327988670029390

namespace A094026

/-- `A000042(A008619(n))-A059841(n)` -/
def P15443327988670029390.Spec : Prop :=
  ∀ n, P15443327988670029390.a n = A094026 n

end A094026

/-! ## A094026.P7800364648344334285

`A000042(A008619(n))-Δ[A080513(n)]`
-/

namespace A094026.P7800364648344334285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A008619 n).toNat - (f1 (n + 1) - f1 n)

end

end A094026.P7800364648344334285

namespace A094026

/-- `A000042(A008619(n))-Δ[A080513(n)]` -/
def P7800364648344334285.Spec : Prop :=
  ∀ n, P7800364648344334285.a n = A094026 n

end A094026

/-! ## A094026.P6298070905342684446

`A000034(n)+A000042(A008619(n))-2`
-/

namespace A094026.P6298070905342684446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + (A000042 (A008619 n).toNat - 2)

end

end A094026.P6298070905342684446

namespace A094026

/-- `A000034(n)+A000042(A008619(n))-2` -/
def P6298070905342684446.Spec : Prop :=
  ∀ n, P6298070905342684446.a n = A094026 n

end A094026

/-! ## A094026.P6794304207879374081

`A000042(∑[A000035(n+1)])-A000035(n+1)`
-/

namespace A094026.P6794304207879374081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A000035 (n + 1)

end

end A094026.P6794304207879374081

namespace A094026

/-- `A000042(∑[A000035(n+1)])-A000035(n+1)` -/
def P6794304207879374081.Spec : Prop :=
  ∀ n, P6794304207879374081.a n = A094026 n

end A094026

/-! ## A094026.P5589860536759289341

`∪[∑[10^n]-1, ∑[10^n]]`
-/

namespace A094026.P5589860536759289341
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

end

end A094026.P5589860536759289341

namespace A094026

/-- `∪[∑[10^n]-1, ∑[10^n]]` -/
def P5589860536759289341.Spec : Prop :=
  ∀ n, (P5589860536759289341.a n : ℤ) = A094026 n

end A094026

/-! ## A094026.P15071368405674000834

`A282416(A059841(n)+n)-A059841(n)`
-/

namespace A094026.P15071368405674000834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282416 (A059841 n + (n : ℤ)).toNat - A059841 n

end

end A094026.P15071368405674000834

namespace A094026

/-- `A282416(A059841(n)+n)-A059841(n)` -/
def P15071368405674000834.Spec : Prop :=
  ∀ n, P15071368405674000834.a n = A094026 n

end A094026

/-!
# A094027: Expansion of x(1+100x)/((1-x^2)(1-100x^2)).

The programs for A094027, the canonical program `A094027.P16502954288643535956` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094027 has offset 0).

The definition of A094027 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+100x^2)/(1-101x^2+100x^4))` (program `A094027.P16502954288643535956`, by `A094027.P16502954288643535956.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094027.P16502954288643535956

`ogf((x+100x^2)/(1-101x^2+100x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094027

/-- `ogf((x+100x^2)/(1-101x^2+100x^4))` -/
def P16502954288643535956.Spec : Prop :=
  ∀ n, P16502954288643535956.a n = A094027 n

theorem P16502954288643535956.correct : P16502954288643535956.Spec := by
  intro n
  simp only [A094027]

end A094027

/-! ## A094027.P8621972794637098301

`2^n*5^(n+1)*((-1)^n/11+1/9)-(-1)^n/2-101/198`
-/

namespace A094027.P8621972794637098301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n * 5 ^ (n + 1) : ℚ) * (((-1) ^ n : ℚ) / 11 + (1 : ℚ) / 9) - ((-1) ^ n : ℚ) / 2 - (101 : ℚ) / 198

end

end A094027.P8621972794637098301

namespace A094027

/-- `2^n*5^(n+1)*((-1)^n/11+1/9)-(-1)^n/2-101/198` -/
def P8621972794637098301.Spec : Prop :=
  ∀ n, P8621972794637098301.a n = (A094027 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8621972794637098301.correct : P8621972794637098301.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094027, Nat.add_sub_cancel, A094027.P8621972794637098301.a, A094027.P16502954288643535956.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094027

/-! ## A094027.P360775518101997132

`∑[gcd(10^n-1, n%2)]`
-/

namespace A094027.P360775518101997132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((10 ^ n : ℤ) - 1) ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P360775518101997132

namespace A094027

/-- `∑[gcd(10^n-1, n%2)]` -/
def P360775518101997132.Spec : Prop :=
  ∀ n, (P360775518101997132.a n : ℤ) = A094027 n

end A094027

/-! ## A094027.P11187644533549140213

`∑[(10^n-1)^log2(gcd(2, n))]`
-/

namespace A094027.P11187644533549140213
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1 : ℝ) ^ (Real.logb 2 (Nat.gcd 2 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P11187644533549140213

namespace A094027

/-- `∑[(10^n-1)^log2(gcd(2, n))]` -/
def P11187644533549140213.Spec : Prop :=
  ∀ n, P11187644533549140213.a n = (A094027 n : ℝ)

end A094027

/-! ## A094027.P11972628184186780660

`∑[(10^n-1)^((n+1)%2)]`
-/

namespace A094027.P11972628184186780660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1) ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P11972628184186780660

namespace A094027

/-- `∑[(10^n-1)^((n+1)%2)]` -/
def P11972628184186780660.Spec : Prop :=
  ∀ n, P11972628184186780660.a n = A094027 n

end A094027

/-! ## A094027.P1166922745724056396

`∑[(10^n-1)^and(1, n+1)]`
-/

namespace A094027.P1166922745724056396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1) ^ Nat.land 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P1166922745724056396

namespace A094027

/-- `∑[(10^n-1)^and(1, n+1)]` -/
def P1166922745724056396.Spec : Prop :=
  ∀ n, P1166922745724056396.a n = A094027 n

end A094027

/-! ## A094027.P15434187044315418135

`∑[gcd(n%2, A002283(n))]`
-/

namespace A094027.P15434187044315418135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A002283 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P15434187044315418135

namespace A094027

/-- `∑[gcd(n%2, A002283(n))]` -/
def P15434187044315418135.Spec : Prop :=
  ∀ n, (P15434187044315418135.a n : ℤ) = A094027 n

end A094027

/-! ## A094027.P9013848612818703159

`∑[gcd(A002283(n), A010673(n))]`
-/

namespace A094027.P9013848612818703159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002283 n) (A010673 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P9013848612818703159

namespace A094027

/-- `∑[gcd(A002283(n), A010673(n))]` -/
def P9013848612818703159.Spec : Prop :=
  ∀ n, (P9013848612818703159.a n : ℤ) = A094027 n

end A094027

/-! ## A094027.P10038386117778675711

`∑[and(A002283(n), A062157(n))]`
-/

namespace A094027.P10038386117778675711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002283 n) (A062157 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094027.P10038386117778675711

namespace A094027

/-- `∑[and(A002283(n), A062157(n))]` -/
def P10038386117778675711.Spec : Prop :=
  ∀ n, P10038386117778675711.a n = A094027 n

end A094027

/-!
# A094028: Expansion of 1/((1-x)*(1-100*x)).

The programs for A094028, the canonical program `A094028.P8051889793332933671` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094028 has offset 0).

The definition of A094028 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-101x+100x^2))` (program `A094028.P8051889793332933671`, by `A094028.P8051889793332933671.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094028.P8051889793332933671

`ogf(1/(1-101x+100x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094028

/-- `ogf(1/(1-101x+100x^2))` -/
def P8051889793332933671.Spec : Prop :=
  ∀ n, P8051889793332933671.a n = A094028 n

theorem P8051889793332933671.correct : P8051889793332933671.Spec := by
  intro n
  simp only [A094028]

end A094028

/-! ## A094028.P8008635117770224489

`100*a(n-1)+1` with `a(0)=1`
-/

namespace A094028.P8008635117770224489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  100 * a (n - 1) + 1

end

end A094028.P8008635117770224489

namespace A094028

/-- `100*a(n-1)+1` -/
def P8008635117770224489.Spec : Prop :=
  ∀ n, (P8008635117770224489.a n : ℤ) = A094028 n

/-- Found by the tactic `generating_function`. -/
theorem P8008635117770224489.correct : P8008635117770224489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094028, Nat.add_sub_cancel, A094028.P8008635117770224489.a, A094028.P8051889793332933671.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094028

/-! ## A094028.P3044588599439674322

`(100^(n+1)-1)/99`
-/

namespace A094028.P3044588599439674322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((100 ^ (n + 1) : ℤ) - 1 : ℚ) / 99

end

end A094028.P3044588599439674322

namespace A094028

/-- `(100^(n+1)-1)/99` -/
def P3044588599439674322.Spec : Prop :=
  ∀ n, P3044588599439674322.a n = (A094028 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3044588599439674322.correct : P3044588599439674322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094028, Nat.add_sub_cancel, A094028.P3044588599439674322.a, A094028.P8051889793332933671.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A094028

/-! ## A094028.P4039679319196803451

`A094027(2*n+1)`
-/

namespace A094028.P4039679319196803451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094027 (2 * n + 1)

end

end A094028.P4039679319196803451

namespace A094028

/-- `A094027(2*n+1)` -/
def P4039679319196803451.Spec : Prop :=
  ∀ n, P4039679319196803451.a n = A094028 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4039679319196803451.correct : P4039679319196803451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094028] [A094028.P4039679319196803451.a, A094028.P8051889793332933671.a] [A094027, A094027.P16502954288643535956.a]

end A094028

/-! ## A094028.P11815762188596347161

`∑[record[(-10)^n]]`
-/

namespace A094028.P11815762188596347161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-10) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094028.P11815762188596347161

namespace A094028

/-- `∑[record[(-10)^n]]` -/
def P11815762188596347161.Spec : Prop :=
  ∀ n, P11815762188596347161.a n = A094028 n

end A094028

/-! ## A094028.P2365638895884613814

`or(1, ∑[100^n])`
-/

namespace A094028.P2365638895884613814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  100 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A094028.P2365638895884613814

namespace A094028

/-- `or(1, ∑[100^n])` -/
def P2365638895884613814.Spec : Prop :=
  ∀ n, (P2365638895884613814.a n : ℤ) = A094028 n

end A094028

/-! ## A094028.P696885738984220866

`and(-3, ∑[(10^n)²])`
-/

namespace A094028.P696885738984220866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (10 ^ n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A094028.P696885738984220866

namespace A094028

/-- `and(-3, ∑[(10^n)²])` -/
def P696885738984220866.Spec : Prop :=
  ∀ n, P696885738984220866.a n = A094028 n

end A094028

/-! ## A094028.P11213531005966144241

`∑[a(n-1)*100]` with `a(0)=1`
-/

namespace A094028.P11213531005966144241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) * 100

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094028.P11213531005966144241

namespace A094028

/-- `∑[a(n-1)*100]` -/
def P11213531005966144241.Spec : Prop :=
  ∀ n, (P11213531005966144241.a n : ℤ) = A094028 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11213531005966144241.correct : P11213531005966144241.Spec := by
  sequence_tactic Tactics.keepers_merged [A094028] [A094028.P11213531005966144241.f1, A094028.P11213531005966144241.a, A094028.P8051889793332933671.a] []

end A094028

/-! ## A094028.P1911941094006027152

`a(n-1)+(10^n)²` with `a(0)=1`
-/

namespace A094028.P1911941094006027152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (10 ^ n) ^ 2

end

end A094028.P1911941094006027152

namespace A094028

/-- `a(n-1)+(10^n)²` -/
def P1911941094006027152.Spec : Prop :=
  ∀ n, (P1911941094006027152.a n : ℤ) = A094028 n

/-- Found by the tactic `generating_function`. -/
theorem P1911941094006027152.correct : P1911941094006027152.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094028, Nat.add_sub_cancel, A094028.P1911941094006027152.a, A094028.P8051889793332933671.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094028

/-! ## A094028.P2946074949598423043

`∑[a(n-1)/(1/10)²]` with `a(0)=1`
-/

namespace A094028.P2946074949598423043
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 10) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094028.P2946074949598423043

namespace A094028

/-- `∑[a(n-1)/(1/10)²]` -/
def P2946074949598423043.Spec : Prop :=
  ∀ n, P2946074949598423043.a n = (A094028 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2946074949598423043.correct : P2946074949598423043.Spec := by
  sequence_tactic Tactics.offset_window_closers [A094028] [A094028.P2946074949598423043.f1, A094028.P2946074949598423043.a, A094028.P8051889793332933671.a] []

end A094028

/-!
# A094029: Number of n-crossing links with alternating braids of 3 strands.

The programs for A094029, there is no canonical definition to state claims against.
-/

/-! ## A094029.P5537197601499952975

`A056357(n+4)-(A008619(n)+1)`
-/

namespace A094029.P5537197601499952975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056357 (n + 4) - (A008619 n + 1)

end

end A094029.P5537197601499952975

/-! ## A094029.P12479116901029275862

`A000011(n+4)-(A008619(n)+2)`
-/

namespace A094029.P12479116901029275862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - (A008619 n + 2)

end

end A094029.P12479116901029275862

/-! ## A094029.P14567659940398654337

`A000011(n+4)-(A004526(n)+3)`
-/

namespace A094029.P14567659940398654337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - (A004526 n + 3)

end

end A094029.P14567659940398654337

/-! ## A094029.P17191708660502223115

`A227910(n+4)-A263768(n+4)`
-/

namespace A094029.P17191708660502223115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227910 (n + 4) - A263768 (n + 4)

end

end A094029.P17191708660502223115

/-! ## A094029.P11098269171047290055

`A000011(n+4)-A263997(n+5)`
-/

namespace A094029.P11098269171047290055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - A263997 (n + 5)

end

end A094029.P11098269171047290055

/-!
# A094030: Number of n-crossing knots with alternating braids of 3 strands.

The programs for A094030, there is no canonical definition to state claims against.
-/

/-! ## A094030.P6378345894651970364

`A000035(n+1)*A094029(n+4)-A094032(n+4)`
-/

namespace A094030.P6378345894651970364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) * A094029 (n + 4) - A094032 (n + 4)

end

end A094030.P6378345894651970364

/-! ## A094030.P315904486342165518

`A094029(n+4)-(A094032(n+4)+A094031(n+4))`
-/

namespace A094030.P315904486342165518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094029 (n + 4) - (A094032 (n + 4) + A094031 (n + 4))

end

end A094030.P315904486342165518

/-! ## A094030.P13703373774313408986

`A056357(n+4)-(A008619(n)+1)-(A094032(n+4)+A094031(n+4))`
-/

namespace A094030.P13703373774313408986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056357 (n + 4) - (A008619 n + 1) - (A094032 (n + 4) + A094031 (n + 4))

end

end A094030.P13703373774313408986

/-! ## A094030.P1982324596711629912

`A000011(n+4)-(A008619(n)+2)-(A094032(n+4)+A094031(n+4))`
-/

namespace A094030.P1982324596711629912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - (A008619 n + 2) - (A094032 (n + 4) + A094031 (n + 4))

end

end A094030.P1982324596711629912

/-! ## A094030.P16251796310731881663

`A000011(n+4)-(A004526(n)+3)-(A094032(n+4)+A094031(n+4))`
-/

namespace A094030.P16251796310731881663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - (A004526 n + 3) - (A094032 (n + 4) + A094031 (n + 4))

end

end A094030.P16251796310731881663

/-!
# A094031: Number of n-crossing 2 component links with alternating braids of 3 strands.

The programs for A094031, there is no canonical definition to state claims against.
-/

/-! ## A094031.P12107375622973942382

`n%2*A094029(n+4)`
-/

namespace A094031.P12107375622973942382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A094029 (n + 4)

end

end A094031.P12107375622973942382

/-! ## A094031.P12885849825592322952

`and(1, n)*A000943(or(1, n))`
-/

namespace A094031.P12885849825592322952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℤ) * A000943 (Nat.lor 1 n)

end

end A094031.P12885849825592322952

/-! ## A094031.P11940703916354307075

`A000035(n)*A094029(n+4)`
-/

namespace A094031.P11940703916354307075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A094029 (n + 4)

end

end A094031.P11940703916354307075

/-! ## A094031.P1427018024865905638

`∑[A062157(n)]*A094029(n+4)`
-/

namespace A094031.P1427018024865905638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A094029 (n + 4)

end

end A094031.P1427018024865905638

/-! ## A094031.P2347263660976733897

`Δ[A004526(n)]*A094029(n+4)`
-/

namespace A094031.P2347263660976733897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A094029 (n + 4)

end

end A094031.P2347263660976733897

/-!
# A094032: Number of n-crossing 3 component links with alternating braids of 3 strands.

The programs for A094032, there is no canonical definition to state claims against.
-/

/-! ## A094032.P9664094570854117468

`A000035(n+1)*A094029(n+4)-A094030(n+4)`
-/

namespace A094032.P9664094570854117468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) * A094029 (n + 4) - A094030 (n + 4)

end

end A094032.P9664094570854117468

/-! ## A094032.P13590956907025505761

`A094029(n+4)-(A094031(n+4)+A094030(n+4))`
-/

namespace A094032.P13590956907025505761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094029 (n + 4) - (A094031 (n + 4) + A094030 (n + 4))

end

end A094032.P13590956907025505761

/-! ## A094032.P9331682918668776638

`A056357(n+4)-(A008619(n)+1)-(A094031(n+4)+A094030(n+4))`
-/

namespace A094032.P9331682918668776638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056357 (n + 4) - (A008619 n + 1) - (A094031 (n + 4) + A094030 (n + 4))

end

end A094032.P9331682918668776638

/-! ## A094032.P1248222252934979191

`A000011(n+4)-(A008619(n)+2)-(A094031(n+4)+A094030(n+4))`
-/

namespace A094032.P1248222252934979191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - (A008619 n + 2) - (A094031 (n + 4) + A094030 (n + 4))

end

end A094032.P1248222252934979191

/-! ## A094032.P1323323561329629610

`A000011(n+4)-(A004526(n)+3)-(A094031(n+4)+A094030(n+4))`
-/

namespace A094032.P1323323561329629610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (n + 4) - (A004526 n + 3) - (A094031 (n + 4) + A094030 (n + 4))

end

end A094032.P1323323561329629610

/-!
# A094033: Number of connected 2-element antichains on a labeled n-set.

The programs for A094033, the canonical program `A094033.P8500141743841796110` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094033 has offset 0).

The definition of A094033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094033.P4461012133303023142

`ogf(3x^3/(1-6x+11x^2-6x^3))`
-/

namespace A094033.P4461012133303023142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 3] [1, -6, 11, -6] n

end

end A094033.P4461012133303023142

namespace A094033

/-- `ogf(3x^3/(1-6x+11x^2-6x^3))` -/
def P4461012133303023142.Spec : Prop :=
  ∀ n, P4461012133303023142.a n = A094033 n

/-- Found by the tactic `generating_function`. -/
theorem P4461012133303023142.correct : P4461012133303023142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094033, Nat.add_sub_cancel, A094033.P4461012133303023142.a, A094033.P8500141743841796110.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094033

/-! ## A094033.P8956935070936522521

`3*A000392(n)`
-/

namespace A094033.P8956935070936522521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000392 n

end

end A094033.P8956935070936522521

namespace A094033

/-- `3*A000392(n)` -/
def P8956935070936522521.Spec : Prop :=
  ∀ n, P8956935070936522521.a n = A094033 n

end A094033

/-! ## A094033.P8500141743841796110

`6*a(n-1)-11*a(n-2)+6*a(n-3)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=3`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094033

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)` -/
def P8500141743841796110.Spec : Prop :=
  ∀ n, P8500141743841796110.a n = A094033 n

theorem P8500141743841796110.correct : P8500141743841796110.Spec := by
  intro n
  simp only [A094033]

end A094033

/-! ## A094033.P14712714190018382612

`∑[ogf(3x^3/(1-5x+6x^2))]`
-/

namespace A094033.P14712714190018382612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 3] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094033.P14712714190018382612

namespace A094033

/-- `∑[ogf(3x^3/(1-5x+6x^2))]` -/
def P14712714190018382612.Spec : Prop :=
  ∀ n, P14712714190018382612.a n = A094033 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14712714190018382612.correct : P14712714190018382612.Spec := by
  sequence_tactic Tactics.keepers_merged [A094033] [A094033.P14712714190018382612.f1, A094033.P14712714190018382612.a, A094033.P8500141743841796110.a] []

end A094033

/-! ## A094033.P3043417585321833216

`3*(a(n-1)+2^(n-2)-1)` with `a(0)=0, a(1)=0`
-/

namespace A094033.P3043417585321833216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  3 * (a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 1)

end

end A094033.P3043417585321833216

namespace A094033

/-- `3*(a(n-1)+2^(n-2)-1)` -/
def P3043417585321833216.Spec : Prop :=
  ∀ n, P3043417585321833216.a n = (A094033 n : ℚ)

end A094033

/-! ## A094033.P11187777852193111361

`3*(ceil(∑[3^(n-2)])-ceil(2^(n-1)))`
-/

namespace A094033.P11187777852193111361
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ - ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉)

end

end A094033.P11187777852193111361

namespace A094033

/-- `3*(ceil(∑[3^(n-2)])-ceil(2^(n-1)))` -/
def P11187777852193111361.Spec : Prop :=
  ∀ n, P11187777852193111361.a n = A094033 n

end A094033

/-! ## A094033.P1984221949447419891

`A094734(n)-ceil(sin(n)²)`
-/

namespace A094033.P1984221949447419891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094734 n - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A094033.P1984221949447419891

namespace A094033

/-- `A094734(n)-ceil(sin(n)²)` -/
def P1984221949447419891.Spec : Prop :=
  ∀ n, P1984221949447419891.a n = A094033 n

end A094033

/-! ## A094033.P15374778470447904688

`∑{d}[2*n, 3*A056482(#)]`
-/

namespace A094033.P15374778470447904688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), 3 * A056482 d

end

end A094033.P15374778470447904688

namespace A094033

/-- `∑{d}[2*n, 3*A056482(#)]` -/
def P15374778470447904688.Spec : Prop :=
  ∀ n, P15374778470447904688.a n = A094033 n

end A094033

/-! ## A094033.P5219238849571319770

`A094734(round(acot(n)+n))-1`
-/

namespace A094033.P5219238849571319770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094734 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat - 1

end

end A094033.P5219238849571319770

namespace A094033

/-- `A094734(round(acot(n)+n))-1` -/
def P5219238849571319770.Spec : Prop :=
  ∀ n, P5219238849571319770.a n = A094033 n

end A094033

/-! ## A094033.P3013225169323871355

`floor(A134063(n)-2^(n-1))`
-/

namespace A094033.P3013225169323871355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A134063 n : ℚ) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A094033.P3013225169323871355

namespace A094033

/-- `floor(A134063(n)-2^(n-1))` -/
def P3013225169323871355.Spec : Prop :=
  ∀ n, P3013225169323871355.a n = A094033 n

end A094033

/-! ## A094033.P10009480450970937065

`A094734(round(sqrt(n²+1)))-1`
-/

namespace A094033.P10009480450970937065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094734 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat - 1

end

end A094033.P10009480450970937065

namespace A094033

/-- `A094734(round(sqrt(n²+1)))-1` -/
def P10009480450970937065.Spec : Prop :=
  ∀ n, P10009480450970937065.a n = A094033 n

end A094033

/-! ## A094033.P5199302498119234081

`A007051(n)-A083329(n)`
-/

namespace A094033.P5199302498119234081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - A083329 n

end

end A094033.P5199302498119234081

namespace A094033

/-- `A007051(n)-A083329(n)` -/
def P5199302498119234081.Spec : Prop :=
  ∀ n, P5199302498119234081.a n = A094033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5199302498119234081.correct : P5199302498119234081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094033] [A094033.P5199302498119234081.a, A094033.P8500141743841796110.a] [A007051, A007051.P7538091996316338365.a, A083329, A083329.P4694049377414067129.a]

end A094033

/-! ## A094033.P5535463027907728805

`A134063(n)-A011782(n)`
-/

namespace A094033.P5535463027907728805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134063 n - A011782 n

end

end A094033.P5535463027907728805

namespace A094033

/-- `A134063(n)-A011782(n)` -/
def P5535463027907728805.Spec : Prop :=
  ∀ n, P5535463027907728805.a n = A094033 n

end A094033

/-! ## A094033.P16939462787325792181

`A115098(n)-A042950(n)`
-/

namespace A094033.P16939462787325792181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115098 n - A042950 n

end

end A094033.P16939462787325792181

namespace A094033

/-- `A115098(n)-A042950(n)` -/
def P16939462787325792181.Spec : Prop :=
  ∀ n, P16939462787325792181.a n = A094033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16939462787325792181.correct : P16939462787325792181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094033] [A094033.P16939462787325792181.a, A094033.P8500141743841796110.a] [A042950, A042950.P4347672096873643109.a, A115098, A115098.P17482726207794591744.a]

end A094033

/-! ## A094033.P11892217620523743556

`A003462(n)-A296953(n)`
-/

namespace A094033.P11892217620523743556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n - A296953 n

end

end A094033.P11892217620523743556

namespace A094033

/-- `A003462(n)-A296953(n)` -/
def P11892217620523743556.Spec : Prop :=
  ∀ n, P11892217620523743556.a n = A094033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11892217620523743556.correct : P11892217620523743556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094033] [A094033.P11892217620523743556.a, A094033.P8500141743841796110.a] [A003462, A003462.P13985754852886705544.a, A296953, A296953.P363088643308766720.a]

end A094033

/-! ## A094033.P8966160456171659241

`A115098(n)-Δ[A003945(n)]`
-/

namespace A094033.P8966160456171659241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115098 n - (f1 (n + 1) - f1 n)

end

end A094033.P8966160456171659241

namespace A094033

/-- `A115098(n)-Δ[A003945(n)]` -/
def P8966160456171659241.Spec : Prop :=
  ∀ n, P8966160456171659241.a n = A094033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8966160456171659241.correct : P8966160456171659241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094033] [A094033.P8966160456171659241.f1, A094033.P8966160456171659241.a, A094033.P8500141743841796110.a] [A003945, A003945.P12788170286662564492.a, A115098, A115098.P17482726207794591744.a]

end A094033

/-! ## A094033.P18325757021360062831

`A007051(n)+1-A042950(n)`
-/

namespace A094033.P18325757021360062831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n + (1 - A042950 n)

end

end A094033.P18325757021360062831

namespace A094033

/-- `A007051(n)+1-A042950(n)` -/
def P18325757021360062831.Spec : Prop :=
  ∀ n, P18325757021360062831.a n = A094033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18325757021360062831.correct : P18325757021360062831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094033] [A094033.P18325757021360062831.a, A094033.P8500141743841796110.a] [A007051, A007051.P7538091996316338365.a, A042950, A042950.P4347672096873643109.a]

end A094033

/-! ## A094033.P1854574939910394570

`A099754(n)-A054135(n+1)`
-/

namespace A094033.P1854574939910394570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099754 n - A054135 (n + 1)

end

end A094033.P1854574939910394570

namespace A094033

/-- `A099754(n)-A054135(n+1)` -/
def P1854574939910394570.Spec : Prop :=
  ∀ n, P1854574939910394570.a n = A094033 n

end A094033

/-! ## A094033.P14133349556929167884

`A094374(n)-A131051(n+1)`
-/

namespace A094033.P14133349556929167884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094374 n - A131051 (n + 1)

end

end A094033.P14133349556929167884

namespace A094033

/-- `A094374(n)-A131051(n+1)` -/
def P14133349556929167884.Spec : Prop :=
  ∀ n, P14133349556929167884.a n = A094033 n

end A094033

/-! ## A094033.P6553124508617444526

`A007051(n)-A266550(n+2)`
-/

namespace A094033.P6553124508617444526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - A266550 (n + 2)

end

end A094033.P6553124508617444526

namespace A094033

/-- `A007051(n)-A266550(n+2)` -/
def P6553124508617444526.Spec : Prop :=
  ∀ n, P6553124508617444526.a n = A094033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6553124508617444526.correct : P6553124508617444526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094033] [A094033.P6553124508617444526.a, A094033.P8500141743841796110.a] [A007051, A007051.P7538091996316338365.a, A266550, A266550.P14581450661997540046.a]

end A094033

/-!
# A094034: Number of connected 3-element antichains on a labeled n-set.

The programs for A094034, there is no canonical definition to state claims against.
-/

/-! ## A094034.P3672646636351671020

`A094735(n)-xor(1, 3^n+3*(1-2^n))`
-/

namespace A094034.P3672646636351671020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094735 n - Int.xor 1 ((3 ^ n : ℤ) + 3 * (1 - (2 ^ n : ℤ)))

end

end A094034.P3672646636351671020

/-! ## A094034.P13521984747164827113

`A094735(n)-A094729(n)`
-/

namespace A094034.P13521984747164827113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094735 n - A094729 n

end

end A094034.P13521984747164827113

/-! ## A094034.P10280950204497521876

`A058809(n)+A094735(n)-A091344(n)`
-/

namespace A094034.P10280950204497521876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058809 n + (A094735 n - A091344 n)

end

end A094034.P10280950204497521876

/-! ## A094034.P17808035856805150774

`A094735(n)-(A158388(n)+A001117(n))`
-/

namespace A094034.P17808035856805150774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094735 n - (A158388 n + A001117 n)

end

end A094034.P17808035856805150774

/-! ## A094034.P7753485431170487646

`A094735(n)-(A094734(n)+A094033(n))`
-/

namespace A094034.P7753485431170487646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094735 n - (A094734 n + A094033 n)

end

end A094034.P7753485431170487646

/-! ## A094034.P10533730301298351042

`A094735(n)-A199108(n)%A005056(n)`
-/

namespace A094034.P10533730301298351042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094735 n - Int.tmod (A199108 n) (A005056 n)

end

end A094034.P10533730301298351042

/-!
# A094035: Number of connected 4-element antichains on a labeled n-set.

The programs for A094035, there is no canonical definition to state claims against.
-/

/-! ## A094035.P4131654472616155226

`A202385(∏[∏{e}[n, 3*#]])`
-/

namespace A094035.P4131654472616155226
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), 3 * Nat.factorization (f2 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202385 (∏ j ∈ Finset.range (n + 1), f1 j + 31)

end

end A094035.P4131654472616155226

/-! ## A094035.P16349187320536507422

`A199363(A026709(n))`
-/

namespace A094035.P16349187320536507422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199363 (A026709 n).toNat

end

end A094035.P16349187320536507422

/-!
# A094036: Number of connected 5-element antichains on a labeled n-set.

The programs for A094036, there is no canonical definition to state claims against.
-/

/-! ## A094036.P14901908006945494825

`A247761(A274843(n²))`
-/

namespace A094036.P14901908006945494825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247761 (A274843 (n ^ 2)).toNat

end

end A094036.P14901908006945494825

/-! ## A094036.P17867283196774254334

`A284689(A184237(n+1))`
-/

namespace A094036.P17867283196774254334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284689 (A184237 (n + 1)).toNat

end

end A094036.P17867283196774254334

/-!
# A094037: Number of connected 6-element antichains on a labeled n-set.

The programs for A094037, there is no canonical definition to state claims against.
-/

/-! ## A094037.P15820741696635800419

`A172310(∑[C(n, 4)]²)`
-/

namespace A094037.P15820741696635800419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172310 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2)

end

end A094037.P15820741696635800419

/-! ## A094037.P16420116561810100198

`∑[A320751(∑[2^n])]`
-/

namespace A094037.P16420116561810100198
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320751 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094037.P16420116561810100198

/-!
# A094038: Binomial transform of (Pell(-n)+Pell(n))/2.

The programs for A094038, the canonical program `A094038.P16651946249266737320` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094038 has offset 0).

The definition of A094038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094038.P9267855489472790904

`ogf((x-2x^2)/(1-4x+8x^3-4x^4))`
-/

namespace A094038.P9267855489472790904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2] [1, -4, 0, 8, -4] n

end

end A094038.P9267855489472790904

namespace A094038

/-- `ogf((x-2x^2)/(1-4x+8x^3-4x^4))` -/
def P9267855489472790904.Spec : Prop :=
  ∀ n, P9267855489472790904.a n = A094038 n

end A094038

/-! ## A094038.P16651946249266737320

`sqrt(2)/8*((2+sqrt(2))^n-(2-sqrt(2))^n+sqrt(2)^n-(-sqrt(2))^n)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094038

/-- `sqrt(2)/8*((2+sqrt(2))^n-(2-sqrt(2))^n+sqrt(2)^n-(-sqrt(2))^n)` -/
def P16651946249266737320.Spec : Prop :=
  ∀ n, P16651946249266737320.a n = (A094038 n : ℝ)

end A094038

/-! ## A094038.P9963199705126263178

`∑[Δ[A030436(n)]*A062112(n)]`
-/

namespace A094038.P9963199705126263178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030436 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A062112 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094038.P9963199705126263178

namespace A094038

/-- `∑[Δ[A030436(n)]*A062112(n)]` -/
def P9963199705126263178.Spec : Prop :=
  ∀ n, P9963199705126263178.a n = A094038 n

end A094038

/-! ## A094038.P18115029027590829145

`∑[A062112(n)*A121720(n+1)]`
-/

namespace A094038.P18115029027590829145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062112 n * A121720 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094038.P18115029027590829145

namespace A094038

/-- `∑[A062112(n)*A121720(n+1)]` -/
def P18115029027590829145.Spec : Prop :=
  ∀ n, P18115029027590829145.a n = A094038 n

end A094038

/-! ## A094038.P12482917824980555677

`∑[(A001882(n+2)-A121720(n+4))*A121720(n+1)]`
-/

namespace A094038.P12482917824980555677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001882 (n + 2) - A121720 (n + 4)) * A121720 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094038.P12482917824980555677

namespace A094038

/-- `∑[(A001882(n+2)-A121720(n+4))*A121720(n+1)]` -/
def P12482917824980555677.Spec : Prop :=
  ∀ n, P12482917824980555677.a n = A094038 n

end A094038

/-! ## A094038.P10358783213018382363

`(A204089(n+1)-A084154(n+1))/2`
-/

namespace A094038.P10358783213018382363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204089 (n + 1) - A084154 (n + 1) : ℚ) / 2

end

end A094038.P10358783213018382363

namespace A094038

/-- `(A204089(n+1)-A084154(n+1))/2` -/
def P10358783213018382363.Spec : Prop :=
  ∀ n, P10358783213018382363.a n = (A094038 n : ℚ)

end A094038

/-! ## A094038.P7380107875081111207

`∑[A121720(n+1)*A228405(A004526(n*(n+2)))]`
-/

namespace A094038.P7380107875081111207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121720 (n + 1) * A228405 (A004526 (n * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094038.P7380107875081111207

namespace A094038

/-- `∑[A121720(n+1)*A228405(A004526(n*(n+2)))]` -/
def P7380107875081111207.Spec : Prop :=
  ∀ n, P7380107875081111207.a n = A094038 n

end A094038

/-!
# A094039: Binomial transform of (Jacobsthal(n) + 2^n*Jacobsthal(-n))/2.

The programs for A094039, the canonical program `A094039.P14153094093738890786` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094039 has offset 0).

The definition of A094039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094039.P14153094093738890786

`ogf((x-2x^2-x^3)/(1-4x+x^2+6x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094039

/-- `ogf((x-2x^2-x^3)/(1-4x+x^2+6x^3))` -/
def P14153094093738890786.Spec : Prop :=
  ∀ n, P14153094093738890786.a n = A094039 n

theorem P14153094093738890786.correct : P14153094093738890786.Spec := by
  intro n
  simp only [A094039]

end A094039

/-! ## A094039.P6879409196476829351

`A000392(n)+floor(∑[2^n/3])`
-/

namespace A094039.P6879409196476829351
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 n + ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A094039.P6879409196476829351

namespace A094039

/-- `A000392(n)+floor(∑[2^n/3])` -/
def P6879409196476829351.Spec : Prop :=
  ∀ n, P6879409196476829351.a n = A094039 n

end A094039

/-! ## A094039.P2432680012703136932

`A000975(n)+A000392(n)`
-/

namespace A094039.P2432680012703136932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n + A000392 n

end

end A094039.P2432680012703136932

namespace A094039

/-- `A000975(n)+A000392(n)` -/
def P2432680012703136932.Spec : Prop :=
  ∀ n, P2432680012703136932.a n = A094039 n

end A094039

/-! ## A094039.P15841594525230929368

`A000975(n)+ceil(∑[3^(n-2)])-A011782(n)`
-/

namespace A094039.P15841594525230929368
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n + (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ - A011782 n)

end

end A094039.P15841594525230929368

namespace A094039

/-- `A000975(n)+ceil(∑[3^(n-2)])-A011782(n)` -/
def P15841594525230929368.Spec : Prop :=
  ∀ n, P15841594525230929368.a n = A094039 n

end A094039

/-! ## A094039.P3556886779524717549

`floor(A087211(n)/2)`
-/

namespace A094039.P3556886779524717549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A087211 n : ℚ) / 2⌋

end

end A094039.P3556886779524717549

namespace A094039

/-- `floor(A087211(n)/2)` -/
def P3556886779524717549.Spec : Prop :=
  ∀ n, P3556886779524717549.a n = A094039 n

end A094039

/-! ## A094039.P10173360075624416457

`Δ[A087432(n)/2]`
-/

namespace A094039.P10173360075624416457
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087432 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A094039.P10173360075624416457

namespace A094039

/-- `Δ[A087432(n)/2]` -/
def P10173360075624416457.Spec : Prop :=
  ∀ n, P10173360075624416457.a n = (A094039 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10173360075624416457.correct : P10173360075624416457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094039, Nat.add_sub_cancel, A094039.P10173360075624416457.f1, A094039.P10173360075624416457.a, A094039.P14153094093738890786.a, A087432, A087432.P4825622516273733442.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2, -1] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 0, 2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 0, 2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A094039

/-! ## A094039.P12334263861130533163

`A085281(n)-A087432(n)`
-/

namespace A094039.P12334263861130533163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085281 n - A087432 n

end

end A094039.P12334263861130533163

namespace A094039

/-- `A085281(n)-A087432(n)` -/
def P12334263861130533163.Spec : Prop :=
  ∀ n, P12334263861130533163.a n = A094039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12334263861130533163.correct : P12334263861130533163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094039, Nat.add_sub_cancel, A094039.P12334263861130533163.a, A094039.P14153094093738890786.a, A085281, A085281.P8686399843652668186.a, A087432, A087432.P4825622516273733442.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2, -1] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 0, 2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 1] [1, -5, 6] [1, 1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A094039

/-! ## A094039.P4720065463540910367

`(A093379(n)+A015518(n))/2`
-/

namespace A094039.P4720065463540910367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093379 n + A015518 n : ℚ) / 2

end

end A094039.P4720065463540910367

namespace A094039

/-- `(A093379(n)+A015518(n))/2` -/
def P4720065463540910367.Spec : Prop :=
  ∀ n, P4720065463540910367.a n = (A094039 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4720065463540910367.correct : P4720065463540910367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094039] [A094039.P4720065463540910367.a, A094039.P14153094093738890786.a] [A015518, A015518.P6264788535366608161.a, A093379, A093379.P7925982103825302141.a]

end A094039

/-! ## A094039.P7669510384816657417

`(A140429(n)+A001045(n))/2`
-/

namespace A094039.P7669510384816657417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140429 n + A001045 n : ℚ) / 2

end

end A094039.P7669510384816657417

namespace A094039

/-- `(A140429(n)+A001045(n))/2` -/
def P7669510384816657417.Spec : Prop :=
  ∀ n, P7669510384816657417.a n = (A094039 n : ℚ)

end A094039

/-! ## A094039.P16012686807177925846

`A085281(n)+A093379(n)-A093379(n+1)`
-/

namespace A094039.P16012686807177925846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085281 n + (A093379 n - A093379 (n + 1))

end

end A094039.P16012686807177925846

namespace A094039

/-- `A085281(n)+A093379(n)-A093379(n+1)` -/
def P16012686807177925846.Spec : Prop :=
  ∀ n, P16012686807177925846.a n = A094039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16012686807177925846.correct : P16012686807177925846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094039, Nat.add_sub_cancel, A094039.P16012686807177925846.a, A094039.P14153094093738890786.a, A085281, A085281.P8686399843652668186.a, A093379, A093379.P7925982103825302141.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2, -1] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -2, -2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2, -2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 1] [1, -5, 6] [1, 1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A094039

/-! ## A094039.P3049164094184755980

`round((2^n+3^n)/6)`
-/

namespace A094039.P3049164094184755980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 ^ n + 3 ^ n : ℚ) / 6)

end

end A094039.P3049164094184755980

namespace A094039

/-- `round((2^n+3^n)/6)` -/
def P3049164094184755980.Spec : Prop :=
  ∀ n, P3049164094184755980.a n = A094039 n

end A094039

/-! ## A094039.P8373244621297474173

`floor(A001550(n)/6)`
-/

namespace A094039.P8373244621297474173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001550 n : ℚ) / 6⌋

end

end A094039.P8373244621297474173

namespace A094039

/-- `floor(A001550(n)/6)` -/
def P8373244621297474173.Spec : Prop :=
  ∀ n, P8373244621297474173.a n = A094039 n

end A094039

/-! ## A094039.P10533316975318394373

`floor(A173657(n)/6)`
-/

namespace A094039.P10533316975318394373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A173657 n : ℚ) / 6⌋

end

end A094039.P10533316975318394373

namespace A094039

/-- `floor(A173657(n)/6)` -/
def P10533316975318394373.Spec : Prop :=
  ∀ n, P10533316975318394373.a n = A094039 n

end A094039

/-! ## A094039.P7414297100150911742

`Δ[Δ[A093379(n)/2]]`
-/

namespace A094039.P7414297100150911742
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093379 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A094039.P7414297100150911742

namespace A094039

/-- `Δ[Δ[A093379(n)/2]]` -/
def P7414297100150911742.Spec : Prop :=
  ∀ n, P7414297100150911742.a n = (A094039 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7414297100150911742.correct : P7414297100150911742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094039, Nat.add_sub_cancel, A094039.P7414297100150911742.f2, A094039.P7414297100150911742.f1, A094039.P7414297100150911742.a, A094039.P14153094093738890786.a, A093379, A093379.P7925982103825302141.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2, -1] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -2, -2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -2, -2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2, -2] [1, -4, 1, 6] [1] [1, -4, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A094039

/-! ## A094039.P12522612640935026029

`floor((A005056(n)+2)/6)`
-/

namespace A094039.P12522612640935026029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005056 n + 2 : ℚ) / 6⌋

end

end A094039.P12522612640935026029

namespace A094039

/-- `floor((A005056(n)+2)/6)` -/
def P12522612640935026029.Spec : Prop :=
  ∀ n, P12522612640935026029.a n = A094039 n

end A094039

/-! ## A094039.P8582518612664501712

`round(A001550(n)/6)%A089382(n)`
-/

namespace A094039.P8582518612664501712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A001550 n : ℚ) / 6)) (A089382 n)

end

end A094039.P8582518612664501712

namespace A094039

/-- `round(A001550(n)/6)%A089382(n)` -/
def P8582518612664501712.Spec : Prop :=
  ∀ n, P8582518612664501712.a n = A094039 n

end A094039

/-!
# A094040: Triangle read by rows: T(n,k) is the number of noncrossing forests with n vertices and k edges.

The programs for A094040, the canonical program `A094040.P5437691485820023086` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094040 has offset 1).

The definition of A094040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6758 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094040.P5437691485820023086

`A001263(n+1)/A007318(n)*A069269(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094040

/-- `A001263(n+1)/A007318(n)*A069269(n)` -/
def P5437691485820023086.Spec : Prop :=
  ∀ n, P5437691485820023086.a n = (A094040 (n + 1) : ℚ)

end A094040

/-! ## A094040.P9135779530778613064

`A094021(A038722(n+1))`
-/

namespace A094040.P9135779530778613064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094021 (A038722 (n + 1)).toNat

end

end A094040.P9135779530778613064

namespace A094040

/-- `A094021(A038722(n+1))` -/
def P9135779530778613064.Spec : Prop :=
  ∀ n, P9135779530778613064.a n = A094040 (n + 1)

end A094040

/-!
# A094041: Beatty sequence for e^Pi - Pi^e - i^i.

The programs for A094041, the canonical program `A094041.P11803999244234992070` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094041 has offset 1).

The definition of A094041 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 625 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094041.P2396461342801020836

`∑[A250445(Δ[A007095(n)])]`
-/

namespace A094041.P2396461342801020836
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250445 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094041.P2396461342801020836

namespace A094041

/-- `∑[A250445(Δ[A007095(n)])]` -/
def P2396461342801020836.Spec : Prop :=
  ∀ n, P2396461342801020836.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P10112668551299182235

`∑[A193870(A222127(9^val(n+1, 9)))]`
-/

namespace A094041.P10112668551299182235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (A222127 (9 ^ SequenceMachineLib.valuation (n + 1) 9)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094041.P10112668551299182235

namespace A094041

/-- `∑[A193870(A222127(9^val(n+1, 9)))]` -/
def P10112668551299182235.Spec : Prop :=
  ∀ n, P10112668551299182235.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P11803999244234992070

`A002264(A002264(A008598(n+1))+n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094041

/-- `A002264(A002264(A008598(n+1))+n+1)` -/
def P11803999244234992070.Spec : Prop :=
  ∀ n, P11803999244234992070.a n = A094041 (n + 1)

theorem P11803999244234992070.correct : P11803999244234992070.Spec := by
  intro n
  simp only [A094041, Nat.add_sub_cancel]

end A094041

/-! ## A094041.P2258307541010094939

`A343609(19*(n+1))`
-/

namespace A094041.P2258307541010094939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343609 (19 * (n + 1))

end

end A094041.P2258307541010094939

namespace A094041

/-- `A343609(19*(n+1))` -/
def P2258307541010094939.Spec : Prop :=
  ∀ n, P2258307541010094939.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P14796602885561898834

`∑[A000040(Δ[A008618(4*5*n)])]`
-/

namespace A094041.P14796602885561898834
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (4 * (5 * n))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094041.P14796602885561898834

namespace A094041

/-- `∑[A000040(Δ[A008618(4*5*n)])]` -/
def P14796602885561898834.Spec : Prop :=
  ∀ n, P14796602885561898834.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P4234985883679263966

`∑[A052901(∑[A146535(n+1)])]`
-/

namespace A094041.P4234985883679263966
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146535 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052901 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094041.P4234985883679263966

namespace A094041

/-- `∑[A052901(∑[A146535(n+1)])]` -/
def P4234985883679263966.Spec : Prop :=
  ∀ n, P4234985883679263966.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P11792828861695110023

`floor(log(A125354(n+1)))`
-/

namespace A094041.P11792828861695110023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A125354 (n + 1) : ℝ)⌋

end

end A094041.P11792828861695110023

namespace A094041

/-- `floor(log(A125354(n+1)))` -/
def P11792828861695110023.Spec : Prop :=
  ∀ n, P11792828861695110023.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P553622978797544859

`∑[A325276(A264981(n+1))]`
-/

namespace A094041.P553622978797544859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325276 (A264981 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094041.P553622978797544859

namespace A094041

/-- `∑[A325276(A264981(n+1))]` -/
def P553622978797544859.Spec : Prop :=
  ∀ n, P553622978797544859.a n = A094041 (n + 1)

end A094041

/-! ## A094041.P820828585024858439

`A016897(n)-A329988(n+1)`
-/

namespace A094041.P820828585024858439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n - A329988 (n + 1)

end

end A094041.P820828585024858439

namespace A094041

/-- `A016897(n)-A329988(n+1)` -/
def P820828585024858439.Spec : Prop :=
  ∀ n, P820828585024858439.a n = A094041 (n + 1)

end A094041

/-!
# A094042: Beatty sequence for e^Pi - Pi^e - i^i.

The programs for A094042, the canonical program `A094042.P7355510371815584698` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094042 has offset 1).

The definition of A094042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 526 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094042.P7355510371815584698

`A059995(A008601(n+1)-1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094042

/-- `A059995(A008601(n+1)-1)` -/
def P7355510371815584698.Spec : Prop :=
  ∀ n, P7355510371815584698.a n = A094042 (n + 1)

theorem P7355510371815584698.correct : P7355510371815584698.Spec := by
  intro n
  simp only [A094042, Nat.add_sub_cancel]

end A094042

/-! ## A094042.P7332433501419383943

`A059995(A008592(2*n+1))-A059995(n+1)`
-/

namespace A094042.P7332433501419383943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A008592 (2 * n + 1)).toNat - A059995 (n + 1)

end

end A094042.P7332433501419383943

namespace A094042

/-- `A059995(A008592(2*n+1))-A059995(n+1)` -/
def P7332433501419383943.Spec : Prop :=
  ∀ n, P7332433501419383943.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P9540223945666661483

`A059995(A017329(2*n+1))-A059995(n+1)`
-/

namespace A094042.P9540223945666661483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A017329 (2 * n + 1)).toNat - A059995 (n + 1)

end

end A094042.P9540223945666661483

namespace A094042

/-- `A059995(A017329(2*n+1))-A059995(n+1)` -/
def P9540223945666661483.Spec : Prop :=
  ∀ n, P9540223945666661483.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P2720459163775534826

`ceil(log2(A001075(n+1)))`
-/

namespace A094042.P2720459163775534826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A001075 (n + 1) : ℝ)⌉

end

end A094042.P2720459163775534826

namespace A094042

/-- `ceil(log2(A001075(n+1)))` -/
def P2720459163775534826.Spec : Prop :=
  ∀ n, P2720459163775534826.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P4934037201571758429

`ceil(log2(A087945(n)))+1`
-/

namespace A094042.P4934037201571758429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A087945 n : ℝ)⌉ + 1

end

end A094042.P4934037201571758429

namespace A094042

/-- `ceil(log2(A087945(n)))+1` -/
def P4934037201571758429.Spec : Prop :=
  ∀ n, P4934037201571758429.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P17633585259865272804

`ceil(log2(A242728(n+1)))`
-/

namespace A094042.P17633585259865272804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A242728 (n + 1) : ℝ)⌉

end

end A094042.P17633585259865272804

namespace A094042

/-- `ceil(log2(A242728(n+1)))` -/
def P17633585259865272804.Spec : Prop :=
  ∀ n, P17633585259865272804.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P8017454920167159162

`round(log2(A001571(n+1)))`
-/

namespace A094042.P8017454920167159162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A001571 (n + 1) : ℝ))

end

end A094042.P8017454920167159162

namespace A094042

/-- `round(log2(A001571(n+1)))` -/
def P8017454920167159162.Spec : Prop :=
  ∀ n, P8017454920167159162.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P9167387427023709953

`round(log2(A146983(n+1)))`
-/

namespace A094042.P9167387427023709953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A146983 (n + 1) : ℝ))

end

end A094042.P9167387427023709953

namespace A094042

/-- `round(log2(A146983(n+1)))` -/
def P9167387427023709953.Spec : Prop :=
  ∀ n, P9167387427023709953.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P2862498993992241463

`round(log2(A192378(n+3)))`
-/

namespace A094042.P2862498993992241463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A192378 (n + 3) : ℝ))

end

end A094042.P2862498993992241463

namespace A094042

/-- `round(log2(A192378(n+3)))` -/
def P2862498993992241463.Spec : Prop :=
  ∀ n, P2862498993992241463.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P16612101664550019966

`ceil(log2(A259593(2*n)))`
-/

namespace A094042.P16612101664550019966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A259593 (2 * n) : ℝ)⌉

end

end A094042.P16612101664550019966

namespace A094042

/-- `ceil(log2(A259593(2*n)))` -/
def P16612101664550019966.Spec : Prop :=
  ∀ n, P16612101664550019966.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P13988818098998678334

`ceil(log2(A092184(n+1)+1))`
-/

namespace A094042.P13988818098998678334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A092184 (n + 1) + 1 : ℝ)⌉

end

end A094042.P13988818098998678334

namespace A094042

/-- `ceil(log2(A092184(n+1)+1))` -/
def P13988818098998678334.Spec : Prop :=
  ∀ n, P13988818098998678334.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P15226533514120680295

`ceil(log2(A259592(2*n+1)))`
-/

namespace A094042.P15226533514120680295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A259592 (2 * n + 1) : ℝ)⌉

end

end A094042.P15226533514120680295

namespace A094042

/-- `ceil(log2(A259592(2*n+1)))` -/
def P15226533514120680295.Spec : Prop :=
  ∀ n, P15226533514120680295.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P4082285845209458911

`round(log2(A216241(2*n+1)))`
-/

namespace A094042.P4082285845209458911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A216241 (2 * n + 1) : ℝ))

end

end A094042.P4082285845209458911

namespace A094042

/-- `round(log2(A216241(2*n+1)))` -/
def P4082285845209458911.Spec : Prop :=
  ∀ n, P4082285845209458911.a n = A094042 (n + 1)

end A094042

/-! ## A094042.P1922181021817523475

`floor(log2(A016064(n+1)))`
-/

namespace A094042.P1922181021817523475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A016064 (n + 1)).toNat

end

end A094042.P1922181021817523475

namespace A094042

/-- `floor(log2(A016064(n+1)))` -/
def P1922181021817523475.Spec : Prop :=
  ∀ n, (P1922181021817523475.a n : ℤ) = A094042 (n + 1)

end A094042

/-! ## A094042.P15417387281154320838

`floor(log2(A129743(n+1)))`
-/

namespace A094042.P15417387281154320838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A129743 (n + 1)).toNat

end

end A094042.P15417387281154320838

namespace A094042

/-- `floor(log2(A129743(n+1)))` -/
def P15417387281154320838.Spec : Prop :=
  ∀ n, (P15417387281154320838.a n : ℤ) = A094042 (n + 1)

end A094042

/-!
# A094043: Alternate composite and prime numbers not included earlier such that every partial concatenation is a prime: a(2n) is prime and a(2n-1) is not prime.

The programs for A094043, there is no canonical definition to state claims against.
-/

/-! ## A094043.P1870880701597089461

`A124063(A062092(n)+1)`
-/

namespace A094043.P1870880701597089461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124063 (A062092 n + 1).toNat

end

end A094043.P1870880701597089461

/-! ## A094043.P1906883537059437725

`A358577(or(1, 2^n)-n)-A249714(n+1)`
-/

namespace A094043.P1906883537059437725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358577 (Nat.lor 1 (2 ^ n) - n) - A249714 (n + 1)

end

end A094043.P1906883537059437725

/-!
# A094046: Triangle read by rows: T(n,k) is the number of noncrossing connected graphs on n nodes on a circle, having exactly k four-sided faces, n>=2, 0<=k<=floor(n/2)-1.

The programs for A094046, there is no canonical definition to state claims against.
-/

/-! ## A094046.P16025361485415823023

`A190271(a(n-3))` with `a(0)=1, a(1)=4, a(2)=22`
-/

namespace A094046.P16025361485415823023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 22] fun n a =>
  A190271 (a (n - 3)).toNat

end

end A094046.P16025361485415823023

/-!
# A094047: Number of seating arrangements of n couples around a round table (up to rotations) so that each person sits between two people of the opposite sex and no couple is seated together.

The programs for A094047, the canonical program `A094047.P15152550463374127486` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094047 has offset 1).

The definition of A094047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094047.P15152550463374127486

`n*((n+1)*(a(n-1)+a(n-2))-4*(-1)^(n+1)*(n-2)!)` with `a(0)=0, a(1)=0, a(2)=2`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094047

/-- `n*((n+1)*(a(n-1)+a(n-2))-4*(-1)^(n+1)*(n-2)!)` -/
def P15152550463374127486.Spec : Prop :=
  ∀ n, P15152550463374127486.a n = A094047 (n + 1)

theorem P15152550463374127486.correct : P15152550463374127486.Spec := by
  intro n
  simp only [A094047, Nat.add_sub_cancel]

end A094047

/-! ## A094047.P4932103504766080684

`2*A306496(n+1)`
-/

namespace A094047.P4932103504766080684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A306496 (n + 1)

end

end A094047.P4932103504766080684

namespace A094047

/-- `2*A306496(n+1)` -/
def P4932103504766080684.Spec : Prop :=
  ∀ n, P4932103504766080684.a n = A094047 (n + 1)

end A094047

/-! ## A094047.P12923351714901385153

`A059375(n+1)/(2*(n+1))`
-/

namespace A094047.P12923351714901385153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059375 (n + 1) : ℚ) / (2 * (n + 1) : ℚ)

end

end A094047.P12923351714901385153

namespace A094047

/-- `A059375(n+1)/(2*(n+1))` -/
def P12923351714901385153.Spec : Prop :=
  ∀ n, P12923351714901385153.a n = (A094047 (n + 1) : ℚ)

end A094047

/-! ## A094047.P10547847602149427944

`A306496(A000027(n+1))+A306496(n+1)`
-/

namespace A094047.P10547847602149427944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306496 (A000027 (n + 1)).toNat + A306496 (n + 1)

end

end A094047.P10547847602149427944

namespace A094047

/-- `A306496(A000027(n+1))+A306496(n+1)` -/
def P10547847602149427944.Spec : Prop :=
  ∀ n, P10547847602149427944.a n = A094047 (n + 1)

end A094047

/-! ## A094047.P16923553475828323717

`(A000166(n+1)-A324621(n))*A000142(n)`
-/

namespace A094047.P16923553475828323717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000166 (n + 1) - A324621 n) * A000142 n

end

end A094047.P16923553475828323717

namespace A094047

/-- `(A000166(n+1)-A324621(n))*A000142(n)` -/
def P16923553475828323717.Spec : Prop :=
  ∀ n, P16923553475828323717.a n = A094047 (n + 1)

end A094047

/-!
# A094048: Let p(n) be the n-th prime congruent to 1 mod 4. Then a(n) = the least m for which m^2+1=p(n)*k^2 has a solution.

The programs for A094048, there is no canonical definition to state claims against.
-/

/-! ## A094048.P706606512686748766

`A006702(p?[4*n+1])`
-/

namespace A094048.P706606512686748766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A094048.P706606512686748766

/-! ## A094048.P8351790773710446767

`filter[A130226(n+2), A059841(#)]`
-/

namespace A094048.P8351790773710446767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130226 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A094048.P8351790773710446767

/-! ## A094048.P8453924117639155399

`filter[A130226(n+2), A260393(#)]`
-/

namespace A094048.P8453924117639155399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130226 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A260393 (f1 j).toNat = 1) n)

end

end A094048.P8453924117639155399

/-!
# A094049: Let p(n) be the n-th prime congruent to 1 mod 4. Then a(n) = the least k for which m^2+1=p(n)*k^2 has a solution.

The programs for A094049, there is no canonical definition to state claims against.
-/

/-! ## A094049.P13546039855739234282

`A006703(p?[4*n+1])`
-/

namespace A094049.P13546039855739234282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A094049.P13546039855739234282

/-!
# A094051: a(n) = phi(phi(p))/2 where p = prime(n).

The programs for A094051, the canonical program `A094051.P17874121840297430644` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094051 has offset 3).

The definition of A094051 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094051.P17874121840297430644

`A008330(n+3)/2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A094051

/-- `A008330(n+3)/2` -/
def P17874121840297430644.Spec : Prop :=
  ∀ n, P17874121840297430644.a n = (A094051 (n + 3) : ℚ)

end A094051

/-! ## A094051.P9587725249093862468

`A000010(A000010(A000040(n+3)))/2`
-/

namespace A094051.P9587725249093862468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A000010 (A000040 (n + 3)).toNat).toNat : ℚ) / 2

end

end A094051.P9587725249093862468

namespace A094051

/-- `A000010(A000010(A000040(n+3)))/2` -/
def P9587725249093862468.Spec : Prop :=
  ∀ n, P9587725249093862468.a n = (A094051 (n + 3) : ℚ)

end A094051

/-! ## A094051.P7335917237064915227

`A023022(A000040(n+3)-1)`
-/

namespace A094051.P7335917237064915227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (A000040 (n + 3) - 1).toNat

end

end A094051.P7335917237064915227

namespace A094051

/-- `A023022(A000040(n+3)-1)` -/
def P7335917237064915227.Spec : Prop :=
  ∀ n, P7335917237064915227.a n = A094051 (n + 3)

end A094051

/-! ## A094051.P14320805423080667039

`A062570(A005097(n+2))/2`
-/

namespace A094051.P14320805423080667039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062570 (A005097 (n + 2)).toNat : ℚ) / 2

end

end A094051.P14320805423080667039

namespace A094051

/-- `A062570(A005097(n+2))/2` -/
def P14320805423080667039.Spec : Prop :=
  ∀ n, P14320805423080667039.a n = (A094051 (n + 3) : ℚ)

end A094051

/-! ## A094051.P15653333047098774753

`Δ[A333315(n+2)/2]`
-/

namespace A094051.P15653333047098774753
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333315 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A094051.P15653333047098774753

namespace A094051

/-- `Δ[A333315(n+2)/2]` -/
def P15653333047098774753.Spec : Prop :=
  ∀ n, P15653333047098774753.a n = (A094051 (n + 3) : ℚ)

end A094051

/-! ## A094051.P5043689534638945051

`A000010(p?[2*n+5]-1)/2`
-/

namespace A094051.P5043689534638945051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) - 1) : ℚ) / 2

end

end A094051.P5043689534638945051

namespace A094051

/-- `A000010(p?[2*n+5]-1)/2` -/
def P5043689534638945051.Spec : Prop :=
  ∀ n, P5043689534638945051.a n = (A094051 (n + 3) : ℚ)

end A094051

/-! ## A094051.P17555882967156254113

`A000010(A165972(n+2))/2`
-/

namespace A094051.P17555882967156254113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A165972 (n + 2)).toNat : ℚ) / 2

end

end A094051.P17555882967156254113

namespace A094051

/-- `A000010(A165972(n+2))/2` -/
def P17555882967156254113.Spec : Prop :=
  ∀ n, P17555882967156254113.a n = (A094051 (n + 3) : ℚ)

end A094051

/-! ## A094051.P446495968551172640

`A004526(A008330(n+3))`
-/

namespace A094051.P446495968551172640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A008330 (n + 3)).toNat

end

end A094051.P446495968551172640

namespace A094051

/-- `A004526(A008330(n+3))` -/
def P446495968551172640.Spec : Prop :=
  ∀ n, P446495968551172640.a n = A094051 (n + 3)

end A094051

/-! ## A094051.P2197035924404399294

`A055034(A005097(n+2))`
-/

namespace A094051.P2197035924404399294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (A005097 (n + 2)).toNat

end

end A094051.P2197035924404399294

namespace A094051

/-- `A055034(A005097(n+2))` -/
def P2197035924404399294.Spec : Prop :=
  ∀ n, P2197035924404399294.a n = A094051 (n + 3)

end A094051

/-! ## A094051.P7069490017477639740

`A023022(p?[2*n+5]-1)`
-/

namespace A094051.P7069490017477639740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) - 1)

end

end A094051.P7069490017477639740

namespace A094051

/-- `A023022(p?[2*n+5]-1)` -/
def P7069490017477639740.Spec : Prop :=
  ∀ n, P7069490017477639740.a n = A094051 (n + 3)

end A094051

/-!
# A094052: Number of walks of length n between two adjacent nodes in the cycle graph C_7.

The programs for A094052, the canonical program `A094052.P10938125387179903899` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094052 has offset 0).

The definition of A094052 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094052.P10938125387179903899

`ogf((x-x^2-x^3)/(1-x-4x^2+3x^3+2x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094052

/-- `ogf((x-x^2-x^3)/(1-x-4x^2+3x^3+2x^4))` -/
def P10938125387179903899.Spec : Prop :=
  ∀ n, P10938125387179903899.a n = A094052 n

theorem P10938125387179903899.correct : P10938125387179903899.Spec := by
  intro n
  simp only [A094052]

end A094052

/-! ## A094052.P18226520776485211886

`2^n/7*∑{#}[6, cos(2*π*#/7)^(n+1)]`
-/

namespace A094052.P18226520776485211886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℚ) / 7 : ℝ) * (∑ k ∈ Finset.range (f1 n + 1), Real.cos (2 * Real.pi * (k : ℝ) / 7) ^ (n + 1))

end

end A094052.P18226520776485211886

namespace A094052

/-- `2^n/7*∑{#}[6, cos(2*π*#/7)^(n+1)]` -/
def P18226520776485211886.Spec : Prop :=
  ∀ n, P18226520776485211886.a n = (A094052 n : ℝ)

end A094052

/-! ## A094052.P1026746742893599052

`A377573(1+n)`
-/

namespace A094052.P1026746742893599052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377573 (1 + n)

end

end A094052.P1026746742893599052

namespace A094052

/-- `A377573(1+n)` -/
def P1026746742893599052.Spec : Prop :=
  ∀ n, P1026746742893599052.a n = A094052 n

end A094052

/-! ## A094052.P17831884556190290762

`a(n-1)+4*a(n-2)-3*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A094052.P17831884556190290762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 3] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 3 * a (n - 3) - 2 * a (n - 4)

end

end A094052.P17831884556190290762

namespace A094052

/-- `a(n-1)+4*a(n-2)-3*a(n-3)-2*a(n-4)` -/
def P17831884556190290762.Spec : Prop :=
  ∀ n, P17831884556190290762.a n = A094052 n

/-- Found by the tactic `generating_function`. -/
theorem P17831884556190290762.correct : P17831884556190290762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094052, Nat.add_sub_cancel, A094052.P17831884556190290762.a, A094052.P10938125387179903899.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094052

/-! ## A094052.P11788187853346889980

`A094659(n+1)/2`
-/

namespace A094052.P11788187853346889980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094659 (n + 1) : ℚ) / 2

end

end A094052.P11788187853346889980

namespace A094052

/-- `A094659(n+1)/2` -/
def P11788187853346889980.Spec : Prop :=
  ∀ n, P11788187853346889980.a n = (A094052 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11788187853346889980.correct : P11788187853346889980.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094052, Nat.add_sub_cancel, A094052.P11788187853346889980.a, A094052.P10938125387179903899.a, A094659, A094659.P6368568436238809265.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -1, -1] [1, -1, -4, 3, 2] [1] [1, -1, -4, 3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A094052

/-! ## A094052.P1920599940916454559

`Δ[∑[A094659(n)]/2]`
-/

namespace A094052.P1920599940916454559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094659 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A094052.P1920599940916454559

namespace A094052

/-- `Δ[∑[A094659(n)]/2]` -/
def P1920599940916454559.Spec : Prop :=
  ∀ n, P1920599940916454559.a n = (A094052 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1920599940916454559.correct : P1920599940916454559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094052] [A094052.P1920599940916454559.f2, A094052.P1920599940916454559.f1, A094052.P1920599940916454559.a, A094052.P10938125387179903899.a] [A094659, A094659.P6368568436238809265.a]

end A094052

/-!
# A094053: Triangle read by rows: T(n,k) = k*(n-k), 1 <= k <= n.

The programs for A094053, the canonical program `A094053.P7632435431613033853` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094053 has offset 1).

The definition of A094053 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(col(n)+1)*(row(n)-col(n))` (program `A094053.P7632435431613033853`, by `A094053.P7632435431613033853.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094053.P7632435431613033853

`(col(n)+1)*(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094053

/-- `(col(n)+1)*(row(n)-col(n))` -/
def P7632435431613033853.Spec : Prop :=
  ∀ n, P7632435431613033853.a n = A094053 (n + 1)

theorem P7632435431613033853.correct : P7632435431613033853.Spec := by
  intro n
  simp only [A094053, Nat.add_sub_cancel]

end A094053

/-! ## A094053.P4731583145116097347

`(row(n)-col(n))*(col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A094053.P4731583145116097347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A094053.P4731583145116097347

namespace A094053

/-- `(row(n)-col(n))*(col(n)+1)` -/
def P4731583145116097347.Spec : Prop :=
  ∀ n, P4731583145116097347.a n = A094053 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4731583145116097347.correct : P4731583145116097347.Spec := by
  intro n
  simp only [A094053, Nat.add_sub_cancel, A094053.P4731583145116097347.a, A094053.P7632435431613033853.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A094053

/-! ## A094053.P472760440594853718

`(col(n)+1)*(row(n)+1-(col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A094053.P472760440594853718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ))

end

end A094053.P472760440594853718

namespace A094053

/-- `(col(n)+1)*(row(n)+1-(col(n)+1))` -/
def P472760440594853718.Spec : Prop :=
  ∀ n, P472760440594853718.a n = A094053 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P472760440594853718.correct : P472760440594853718.Spec := by
  intro n
  simp only [A094053, Nat.add_sub_cancel, A094053.P472760440594853718.a, A094053.P7632435431613033853.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A094053

/-! ## A094053.P9182938693847901860

`col(1+n)+T(n-1,k)` with `a(0)=0`
-/

namespace A094053.P9182938693847901860
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triCol (1 + n) + SequenceMachineLib.triUp a n

end

end A094053.P9182938693847901860

namespace A094053

/-- `col(1+n)+T(n-1,k)` -/
def P9182938693847901860.Spec : Prop :=
  ∀ n, (P9182938693847901860.a n : ℤ) = A094053 (n + 1)

end A094053

/-! ## A094053.P3180809165063103858

`∑[row(n)-2*col(n)]`
-/

namespace A094053.P3180809165063103858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094053.P3180809165063103858

namespace A094053

/-- `∑[row(n)-2*col(n)]` -/
def P3180809165063103858.Spec : Prop :=
  ∀ n, P3180809165063103858.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P6549880780908976594

`row(n)-col(n)+T(n-1,k-1)` with `a(0)=0`
-/

namespace A094053.P6549880780908976594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n

end

end A094053.P6549880780908976594

namespace A094053

/-- `row(n)-col(n)+T(n-1,k-1)` -/
def P6549880780908976594.Spec : Prop :=
  ∀ n, P6549880780908976594.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P11931845850407724181

`∑[fp[∑[n]]²]%(n+1)`
-/

namespace A094053.P11931845850407724181
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)

end

end A094053.P11931845850407724181

namespace A094053

/-- `∑[fp[∑[n]]²]%(n+1)` -/
def P11931845850407724181.Spec : Prop :=
  ∀ n, (P11931845850407724181.a n : ℤ) = A094053 (n + 1)

end A094053

/-! ## A094053.P12291828406230363835

`∑[fp[∑[n]]²]-(n+1)²`
-/

namespace A094053.P12291828406230363835
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n + 1) ^ 2 : ℤ)

end

end A094053.P12291828406230363835

namespace A094053

/-- `∑[fp[∑[n]]²]-(n+1)²` -/
def P12291828406230363835.Spec : Prop :=
  ∀ n, P12291828406230363835.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P7816071809256138143

`∑[∑[char[∑[n]]]²]%(n+1)`
-/

namespace A094053.P7816071809256138143
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)

end

end A094053.P7816071809256138143

namespace A094053

/-- `∑[∑[char[∑[n]]]²]%(n+1)` -/
def P7816071809256138143.Spec : Prop :=
  ∀ n, (P7816071809256138143.a n : ℤ) = A094053 (n + 1)

end A094053

/-! ## A094053.P16178136288141078598

`∑[row(n)-col(n)]-∑[col(n)]`
-/

namespace A094053.P16178136288141078598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A094053.P16178136288141078598

namespace A094053

/-- `∑[row(n)-col(n)]-∑[col(n)]` -/
def P16178136288141078598.Spec : Prop :=
  ∀ n, P16178136288141078598.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P11100651674796139285

`∑[∑[char[∑[n]]]²]-(n+1)²`
-/

namespace A094053.P11100651674796139285
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n + 1) ^ 2 : ℤ)

end

end A094053.P11100651674796139285

namespace A094053

/-- `∑[∑[char[∑[n]]]²]-(n+1)²` -/
def P11100651674796139285.Spec : Prop :=
  ∀ n, P11100651674796139285.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P18434308734781053034

`∑[∑[2*n]%comp[∑[n]]-n]`
-/

namespace A094053.P18434308734781053034
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j) % SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094053.P18434308734781053034

namespace A094053

/-- `∑[∑[2*n]%comp[∑[n]]-n]` -/
def P18434308734781053034.Spec : Prop :=
  ∀ n, P18434308734781053034.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P13142433605233752903

`∑[A114327(n)]`
-/

namespace A094053.P13142433605233752903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094053.P13142433605233752903

namespace A094053

/-- `∑[A114327(n)]` -/
def P13142433605233752903.Spec : Prop :=
  ∀ n, P13142433605233752903.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P7221401441372698849

`∑[1-A127948(n)]`
-/

namespace A094053.P7221401441372698849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A127948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094053.P7221401441372698849

namespace A094053

/-- `∑[1-A127948(n)]` -/
def P7221401441372698849.Spec : Prop :=
  ∀ n, P7221401441372698849.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P12860243758971238975

`∑[A061579(n)-n]`
-/

namespace A094053.P12860243758971238975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094053.P12860243758971238975

namespace A094053

/-- `∑[A061579(n)-n]` -/
def P12860243758971238975.Spec : Prop :=
  ∀ n, P12860243758971238975.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P8409401960220168134

`∑[A038722(n+1)-(n+1)]`
-/

namespace A094053.P8409401960220168134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094053.P8409401960220168134

namespace A094053

/-- `∑[A038722(n+1)-(n+1)]` -/
def P8409401960220168134.Spec : Prop :=
  ∀ n, P8409401960220168134.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P13431464805077194590

`A025581(n)*A128227(n)`
-/

namespace A094053.P13431464805077194590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A128227 n

end

end A094053.P13431464805077194590

namespace A094053

/-- `A025581(n)*A128227(n)` -/
def P13431464805077194590.Spec : Prop :=
  ∀ n, P13431464805077194590.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P13053014722203489894

`A025581(n)*A193738(n)`
-/

namespace A094053.P13053014722203489894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A193738 n

end

end A094053.P13053014722203489894

namespace A094053

/-- `A025581(n)*A193738(n)` -/
def P13053014722203489894.Spec : Prop :=
  ∀ n, P13053014722203489894.a n = A094053 (n + 1)

end A094053

/-! ## A094053.P8338715056815354791

`A002260(n+1)*A025581(n)`
-/

namespace A094053.P8338715056815354791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A025581 n

end

end A094053.P8338715056815354791

namespace A094053

/-- `A002260(n+1)*A025581(n)` -/
def P8338715056815354791.Spec : Prop :=
  ∀ n, P8338715056815354791.a n = A094053 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8338715056815354791.correct : P8338715056815354791.Spec := by
  intro n
  simp only [A094053, Nat.add_sub_cancel, A094053.P8338715056815354791.a, A094053.P7632435431613033853.a, A002260, A002260.P9170571874073898642.a, A025581, A025581.P16112744757063613497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094053

/-! ## A094053.P7898595605966304247

`A025581(n)*A048151(n+1)`
-/

namespace A094053.P7898595605966304247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A048151 (n + 1)

end

end A094053.P7898595605966304247

namespace A094053

/-- `A025581(n)*A048151(n+1)` -/
def P7898595605966304247.Spec : Prop :=
  ∀ n, P7898595605966304247.a n = A094053 (n + 1)

end A094053

/-!
# A094054: a(n) = round( (sqrt n)^(sqrt n) ).

The programs for A094054, the canonical program `A094054.P10023981852038633668` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094054 has offset 1).

The definition of A094054 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1085 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094054.P10023981852038633668

`round(sqrt((n+1)^sqrt(n+1)))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094054

/-- `round(sqrt((n+1)^sqrt(n+1)))` -/
def P10023981852038633668.Spec : Prop :=
  ∀ n, P10023981852038633668.a n = A094054 (n + 1)

theorem P10023981852038633668.correct : P10023981852038633668.Spec := by
  intro n
  simp only [A094054, Nat.add_sub_cancel]

end A094054

/-! ## A094054.P5922719974414745200

`floor(sqrt(A094093(n+1)+A066641(n+1)))`
-/

namespace A094054.P5922719974414745200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A094093 (n + 1) + A066641 (n + 1))

end

end A094054.P5922719974414745200

namespace A094054

/-- `floor(sqrt(A094093(n+1)+A066641(n+1)))` -/
def P5922719974414745200.Spec : Prop :=
  ∀ n, P5922719974414745200.a n = A094054 (n + 1)

end A094054

/-! ## A094054.P11304410584111699967

`round(sqrt(A088177(n+1)+A066641(n+1))+n)-n`
-/

namespace A094054.P11304410584111699967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A088177 (n + 1) + A066641 (n + 1) : ℝ) + (n : ℝ)) - (n : ℤ)

end

end A094054.P11304410584111699967

namespace A094054

/-- `round(sqrt(A088177(n+1)+A066641(n+1))+n)-n` -/
def P11304410584111699967.Spec : Prop :=
  ∀ n, P11304410584111699967.a n = A094054 (n + 1)

end A094054

/-! ## A094054.P6573179621626114383

`∑[∑[A025877(A320448(n+1))]]`
-/

namespace A094054.P6573179621626114383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025877 (A320448 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094054.P6573179621626114383

namespace A094054

/-- `∑[∑[A025877(A320448(n+1))]]` -/
def P6573179621626114383.Spec : Prop :=
  ∀ n, P6573179621626114383.a n = A094054 (n + 1)

end A094054

/-! ## A094054.P12604683990026550400

`A172471(∑[A327931(A216264(n))])`
-/

namespace A094054.P12604683990026550400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327931 (A216264 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A094054.P12604683990026550400

namespace A094054

/-- `A172471(∑[A327931(A216264(n))])` -/
def P12604683990026550400.Spec : Prop :=
  ∀ n, P12604683990026550400.a n = A094054 (n + 1)

end A094054

/-!
# A094056: Number of digits in A002860(n) (number of Latin squares).

The programs for A094056, there is no canonical definition to state claims against.
-/

/-! ## A094056.P9240659590729552640

`∑[a(n-3)+4]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=3, a(5)=3`
-/

namespace A094056.P9240659590729552640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 1, 3, 3] fun n f1 =>
  f1 (n - 3) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094056.P9240659590729552640

/-! ## A094056.P17337499036460497544

`ceil(∑[ceil(log2((n+1)^(n-1)+1))]/3)`
-/

namespace A094056.P17337499036460497544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌉

end

end A094056.P17337499036460497544

/-! ## A094056.P16630756163870571430

`A275692(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A094056.P16630756163870571430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A275692 n + a (n - 2)

end

end A094056.P16630756163870571430

/-! ## A094056.P879449636248752079

`floor(∑[log2(A331875(n+1))])+1`
-/

namespace A094056.P879449636248752079
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A331875 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + 1

end

end A094056.P879449636248752079

/-! ## A094056.P7870471627364558439

`∑[A004273(round(abs(1-n)/ϕ))]`
-/

namespace A094056.P7870471627364558439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (SequenceMachineLib.roundAway ((|1 - (n : ℤ)| : ℝ) / Real.goldenRatio)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094056.P7870471627364558439

/-!
# A094057: Number of decimal digits of Lucas(2^n).

The programs for A094057, there is no canonical definition to state claims against.
-/

/-! ## A094057.P248055298187556554

`ceil(A068070(n)/5^n)`
-/

namespace A094057.P248055298187556554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A068070 n : ℚ) / (5 ^ n : ℚ)⌉

end

end A094057.P248055298187556554

/-! ## A094057.P1977620823109180414

`A386758(2^n)`
-/

namespace A094057.P1977620823109180414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386758 (2 ^ n)

end

end A094057.P1977620823109180414

/-! ## A094057.P15659938553514610393

`A060384(2+2^n)`
-/

namespace A094057.P15659938553514610393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (2 + 2 ^ n)

end

end A094057.P15659938553514610393

/-! ## A094057.P5354222059130963927

`A386758(A000225(n)+6)-1`
-/

namespace A094057.P5354222059130963927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386758 (A000225 n + 6).toNat - 1

end

end A094057.P5354222059130963927

/-!
# A094058: Positions of ones in binary expansion of e/4.

The programs for A094058, there is no canonical definition to state claims against.
-/

/-! ## A094058.P4514751400514483466

`∪[A293794(n+1), A293795(n+1)]`
-/

namespace A094058.P4514751400514483466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A094058.P4514751400514483466

/-! ## A094058.P5148323167765473423

`fp[A369870(n+1)]+1`
-/

namespace A094058.P5148323167765473423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369870 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A094058.P5148323167765473423

/-! ## A094058.P15040645929643635285

`lt[0, A004593(2+n)]+1`
-/

namespace A094058.P15040645929643635285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004593 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A094058.P15040645929643635285

/-! ## A094058.P14199768081008326077

`eq[1, A004593(n+2)]+1`
-/

namespace A094058.P14199768081008326077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004593 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A094058.P14199768081008326077

/-! ## A094058.P3730685424763727874

`record[(n+1)*A004593(n+3)+1]`
-/

namespace A094058.P3730685424763727874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A004593 (n + 3) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094058.P3730685424763727874

/-! ## A094058.P1275804403622250841

`record[A000027(n+1)*A004593(n+2)]`
-/

namespace A094058.P1275804403622250841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A004593 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094058.P1275804403622250841

/-! ## A094058.P8417523881628115729

`record[A004593(n+2)*A008619(2*n)]`
-/

namespace A094058.P8417523881628115729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004593 (n + 2) * A008619 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094058.P8417523881628115729

/-! ## A094058.P9877765110761462090

`A029579(record[A004593(n+2)*A005843(n)])`
-/

namespace A094058.P9877765110761462090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004593 (n + 2) * A005843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A094058.P9877765110761462090

/-! ## A094058.P2314612561774305933

`A136044(n+2)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A094058.P2314612561774305933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A136044 (n + 2) + a (n - 1)

end

end A094058.P2314612561774305933

/-!
# A094060: Number of walks of length n on hexagonal grid that start and end at the origin. Intermediate returns to the origin are not permitted.

The programs for A094060, there is no canonical definition to state claims against.
-/

/-! ## A094060.P1344835689433865069

`A028971(A134958(n)-1)`
-/

namespace A094060.P1344835689433865069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028971 (A134958 n - 1).toNat

end

end A094060.P1344835689433865069

/-! ## A094060.P12699450632080011683

`∑{d}[A113980(A166753(n)), gcd(n, #)]`
-/

namespace A094060.P12699450632080011683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113980 (A166753 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.gcd n d

end

end A094060.P12699450632080011683

/-!
# A094061: Number of n-moves paths of a king starting and ending at the origin of an infinite chessboard.

The programs for A094061, the canonical program `A094061.P14834193686850474365` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094061 has offset 0).

The definition of A094061 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094061.P14834193686850474365

`∑{#}[n, (-1)^(n-#)*C(n, #)*A002426(#)²]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094061

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A002426(#)²]` -/
def P14834193686850474365.Spec : Prop :=
  ∀ n, P14834193686850474365.a n = (A094061 n : ℚ)

end A094061

/-! ## A094061.P7296431198586896038

`A329074(∑[n+1]+1)`
-/

namespace A094061.P7296431198586896038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329074 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A094061.P7296431198586896038

namespace A094061

/-- `A329074(∑[n+1]+1)` -/
def P7296431198586896038.Spec : Prop :=
  ∀ n, P7296431198586896038.a n = A094061 n

end A094061

/-! ## A094061.P15934051475300303267

`A329816(∑[2*n])`
-/

namespace A094061.P15934051475300303267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329816 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A094061.P15934051475300303267

namespace A094061

/-- `A329816(∑[2*n])` -/
def P15934051475300303267.Spec : Prop :=
  ∀ n, P15934051475300303267.a n = A094061 n

end A094061

/-!
# A094062: a(n) = ceiling((3-sqrt(3))*4^(n-3)) + 1 for n>=2, a(1)=1.

The programs for A094062, the canonical program `A094062.P10718842860640723893` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094062 has offset 1).

The definition of A094062 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094062.P15236298078670083803

`record[A101360(n)-A169585(n)]`
-/

namespace A094062.P15236298078670083803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 n - A169585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094062.P15236298078670083803

namespace A094062

/-- `record[A101360(n)-A169585(n)]` -/
def P15236298078670083803.Spec : Prop :=
  ∀ n, P15236298078670083803.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P10718842860640723893

`A101360(n+1)-A000007(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094062

/-- `A101360(n+1)-A000007(n)` -/
def P10718842860640723893.Spec : Prop :=
  ∀ n, P10718842860640723893.a n = A094062 (n + 1)

theorem P10718842860640723893.correct : P10718842860640723893.Spec := by
  intro n
  simp only [A094062, Nat.add_sub_cancel]

end A094062

/-! ## A094062.P13579519451389007248

`A101360(1+n)-A036987(2*n)`
-/

namespace A094062.P13579519451389007248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (1 + n) - A036987 (2 * n)

end

end A094062.P13579519451389007248

namespace A094062

/-- `A101360(1+n)-A036987(2*n)` -/
def P13579519451389007248.Spec : Prop :=
  ∀ n, P13579519451389007248.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P7434857181503944698

`A101360(n+1)-A105348(2*n)`
-/

namespace A094062.P7434857181503944698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - A105348 (2 * n)

end

end A094062.P7434857181503944698

namespace A094062

/-- `A101360(n+1)-A105348(2*n)` -/
def P7434857181503944698.Spec : Prop :=
  ∀ n, P7434857181503944698.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P3529686821139762682

`A101360(n+1)-A134746(2*n)`
-/

namespace A094062.P3529686821139762682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - A134746 (2 * n)

end

end A094062.P3529686821139762682

namespace A094062

/-- `A101360(n+1)-A134746(2*n)` -/
def P3529686821139762682.Spec : Prop :=
  ∀ n, P3529686821139762682.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P7316259573725735021

`A101360(n+1)-A169585(2*n)`
-/

namespace A094062.P7316259573725735021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - A169585 (2 * n)

end

end A094062.P7316259573725735021

namespace A094062

/-- `A101360(n+1)-A169585(2*n)` -/
def P7316259573725735021.Spec : Prop :=
  ∀ n, P7316259573725735021.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P9161577705097829475

`A101360(n+1)-A209229(n²+2)`
-/

namespace A094062.P9161577705097829475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - A209229 (n ^ 2 + 2)

end

end A094062.P9161577705097829475

namespace A094062

/-- `A101360(n+1)-A209229(n²+2)` -/
def P9161577705097829475.Spec : Prop :=
  ∀ n, P9161577705097829475.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P14825608632090654772

`A101360(n+1)-A049084(2*(n+1))`
-/

namespace A094062.P14825608632090654772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - A049084 (2 * (n + 1))

end

end A094062.P14825608632090654772

namespace A094062

/-- `A101360(n+1)-A049084(2*(n+1))` -/
def P14825608632090654772.Spec : Prop :=
  ∀ n, P14825608632090654772.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P18431877101446749233

`A101360(n+1)-A322585(2*n+1)`
-/

namespace A094062.P18431877101446749233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - A322585 (2 * n + 1)

end

end A094062.P18431877101446749233

namespace A094062

/-- `A101360(n+1)-A322585(2*n+1)` -/
def P18431877101446749233.Spec : Prop :=
  ∀ n, P18431877101446749233.a n = A094062 (n + 1)

end A094062

/-! ## A094062.P7251353713341852815

`A101360(n+1)/(A000007(2*n)+1)`
-/

namespace A094062.P7251353713341852815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101360 (n + 1) : ℚ) / (A000007 (2 * n) + 1 : ℚ)

end

end A094062.P7251353713341852815

namespace A094062

/-- `A101360(n+1)/(A000007(2*n)+1)` -/
def P7251353713341852815.Spec : Prop :=
  ∀ n, P7251353713341852815.a n = (A094062 (n + 1) : ℚ)

end A094062

/-! ## A094062.P17643460444480494477

`A101360(n+1)-A006093(n+1)%2`
-/

namespace A094062.P17643460444480494477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101360 (n + 1) - Int.tmod (A006093 (n + 1)) 2

end

end A094062.P17643460444480494477

namespace A094062

/-- `A101360(n+1)-A006093(n+1)%2` -/
def P17643460444480494477.Spec : Prop :=
  ∀ n, P17643460444480494477.a n = A094062 (n + 1)

end A094062

/-!
# A094064: Sequences has the properties shown in the Comments lines.

The programs for A094064, the canonical program `A094064.P17439103977011875938` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094064 has offset 0).

The definition of A094064 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094064.P6864471585163663186

`A060576(n)+A020703(A028310(n))`
-/

namespace A094064.P6864471585163663186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n + A020703 (A028310 n).toNat

end

end A094064.P6864471585163663186

namespace A094064

/-- `A060576(n)+A020703(A028310(n))` -/
def P6864471585163663186.Spec : Prop :=
  ∀ n, P6864471585163663186.a n = A094064 n

end A094064

/-! ## A094064.P13800244488635025320

`A060576(n)+A020703(A000007(n)+n)`
-/

namespace A094064.P13800244488635025320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n + A020703 (A000007 n + (n : ℤ)).toNat

end

end A094064.P13800244488635025320

namespace A094064

/-- `A060576(n)+A020703(A000007(n)+n)` -/
def P13800244488635025320.Spec : Prop :=
  ∀ n, P13800244488635025320.a n = A094064 n

end A094064

/-! ## A094064.P17439103977011875938

`A057427(A004442(n))+A020703(A028310(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094064

/-- `A057427(A004442(n))+A020703(A028310(n))` -/
def P17439103977011875938.Spec : Prop :=
  ∀ n, P17439103977011875938.a n = A094064 n

theorem P17439103977011875938.correct : P17439103977011875938.Spec := by
  intro n
  simp only [A094064]

end A094064

/-! ## A094064.P2851229778973987179

`A057427(A007599(n))+A020703(A028310(n))`
-/

namespace A094064.P2851229778973987179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A007599 n).toNat + A020703 (A028310 n).toNat

end

end A094064.P2851229778973987179

namespace A094064

/-- `A057427(A007599(n))+A020703(A028310(n))` -/
def P2851229778973987179.Spec : Prop :=
  ∀ n, P2851229778973987179.a n = A094064 n

end A094064

/-! ## A094064.P15287268515411686225

`A060576(n)+A020703(A065033(2*n))`
-/

namespace A094064.P15287268515411686225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n + A020703 (A065033 (2 * n)).toNat

end

end A094064.P15287268515411686225

namespace A094064

/-- `A060576(n)+A020703(A065033(2*n))` -/
def P15287268515411686225.Spec : Prop :=
  ∀ n, P15287268515411686225.a n = A094064 n

end A094064

/-! ## A094064.P3449014607199486712

`A060576(n)+A020703(A123108(2*n))`
-/

namespace A094064.P3449014607199486712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n + A020703 (A123108 (2 * n)).toNat

end

end A094064.P3449014607199486712

namespace A094064

/-- `A060576(n)+A020703(A123108(2*n))` -/
def P3449014607199486712.Spec : Prop :=
  ∀ n, P3449014607199486712.a n = A094064 n

end A094064

/-! ## A094064.P4153460021207581204

`A020703(A123108(2*n))+1-A063524(n)`
-/

namespace A094064.P4153460021207581204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (A123108 (2 * n)).toNat + (1 - A063524 n)

end

end A094064.P4153460021207581204

namespace A094064

/-- `A020703(A123108(2*n))+1-A063524(n)` -/
def P4153460021207581204.Spec : Prop :=
  ∀ n, P4153460021207581204.a n = A094064 n

end A094064

/-! ## A094064.P13244221117721716307

`A057427(A008611(n))+A020703(A123108(2*n))`
-/

namespace A094064.P13244221117721716307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A008611 n).toNat + A020703 (A123108 (2 * n)).toNat

end

end A094064.P13244221117721716307

namespace A094064

/-- `A057427(A008611(n))+A020703(A123108(2*n))` -/
def P13244221117721716307.Spec : Prop :=
  ∀ n, P13244221117721716307.a n = A094064 n

end A094064

/-! ## A094064.P15974723698770458996

`A023532(p?[2*n+1])+A020703(A123108(2*n))`
-/

namespace A094064.P15974723698770458996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) + A020703 (A123108 (2 * n)).toNat

end

end A094064.P15974723698770458996

namespace A094064

/-- `A023532(p?[2*n+1])+A020703(A123108(2*n))` -/
def P15974723698770458996.Spec : Prop :=
  ∀ n, P15974723698770458996.a n = A094064 n

end A094064

/-!
# A094065: Asymptotic form for prime.

The programs for A094065, there is no canonical definition to state claims against.
-/

/-! ## A094065.P18300583729810297166

`A259361(∑[A325459(A017029(n))])`
-/

namespace A094065.P18300583729810297166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325459 (A017029 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A094065.P18300583729810297166

/-! ## A094065.P11200352307329864927

`A277903(∑[∑[A084626(n)]])`
-/

namespace A094065.P11200352307329864927
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084626 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277903 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A094065.P11200352307329864927

/-! ## A094065.P16461774634286595218

`A016825(n)-A035100(A333147(3*n+2))`
-/

namespace A094065.P16461774634286595218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n - A035100 (A333147 (3 * n + 2)).toNat

end

end A094065.P16461774634286595218

/-! ## A094065.P10960361955216477389

`ceil(log2(A348802(n+1)))`
-/

namespace A094065.P10960361955216477389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A348802 (n + 1) : ℝ)⌉

end

end A094065.P10960361955216477389

/-! ## A094065.P12214645965544687348

`floor(∑[log(A082722(n+1))])`
-/

namespace A094065.P12214645965544687348
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A082722 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A094065.P12214645965544687348

/-!
# A094068: Lessers of twin prime pairs whose greater has a prime prime index.

The programs for A094068, the canonical program `A094068.P5395445372690592856` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094068 has offset 1).

The definition of A094068 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4249 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094068.P5395445372690592856

`∩[A001359(n+1), A006450(n+1)-2]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A094068

/-- `∩[A001359(n+1), A006450(n+1)-2]` -/
def P5395445372690592856.Spec : Prop :=
  ∀ n, (P5395445372690592856.a n : ℤ) = A094068 (n + 1)

theorem P5395445372690592856.correct : P5395445372690592856.Spec := by
  intro n
  simp only [A094068, Nat.add_sub_cancel]

end A094068

/-! ## A094068.P4787820951071834016

`∩[A001359(n+1), A055003(n+1)]`
-/

namespace A094068.P4787820951071834016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P4787820951071834016

namespace A094068

/-- `∩[A001359(n+1), A055003(n+1)]` -/
def P4787820951071834016.Spec : Prop :=
  ∀ n, (P4787820951071834016.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P11828134796703078631

`∩[A001359(n+1), A175248(n+1)]`
-/

namespace A094068.P11828134796703078631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P11828134796703078631

namespace A094068

/-- `∩[A001359(n+1), A175248(n+1)]` -/
def P11828134796703078631.Spec : Prop :=
  ∀ n, (P11828134796703078631.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P17091171758868756680

`∩[A001359(n+1), A175247(n+1)-2]`
-/

namespace A094068.P17091171758868756680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175247 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P17091171758868756680

namespace A094068

/-- `∩[A001359(n+1), A175247(n+1)-2]` -/
def P17091171758868756680.Spec : Prop :=
  ∀ n, (P17091171758868756680.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P13709132314329757500

`∩[A001359(n+1), A302592(n+1)-2]`
-/

namespace A094068.P13709132314329757500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302592 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P13709132314329757500

namespace A094068

/-- `∩[A001359(n+1), A302592(n+1)-2]` -/
def P13709132314329757500.Spec : Prop :=
  ∀ n, (P13709132314329757500.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P2916538774461499397

`∩[A001359(n+1), A302596(n+1)-2]`
-/

namespace A094068.P2916538774461499397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302596 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P2916538774461499397

namespace A094068

/-- `∩[A001359(n+1), A302596(n+1)-2]` -/
def P2916538774461499397.Spec : Prop :=
  ∀ n, (P2916538774461499397.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P2609741572893200378

`∩[A054799(n+1), A055003(n+1)]`
-/

namespace A094068.P2609741572893200378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P2609741572893200378

namespace A094068

/-- `∩[A054799(n+1), A055003(n+1)]` -/
def P2609741572893200378.Spec : Prop :=
  ∀ n, (P2609741572893200378.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P11400233691565615080

`∩[A054799(n+1), A175248(n+1)]`
-/

namespace A094068.P11400233691565615080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P11400233691565615080

namespace A094068

/-- `∩[A054799(n+1), A175248(n+1)]` -/
def P11400233691565615080.Spec : Prop :=
  ∀ n, (P11400233691565615080.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P11506157116328138816

`∩[A055003(n+1), A181747(n+1)]`
-/

namespace A094068.P11506157116328138816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P11506157116328138816

namespace A094068

/-- `∩[A055003(n+1), A181747(n+1)]` -/
def P11506157116328138816.Spec : Prop :=
  ∀ n, (P11506157116328138816.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P10496644133704587531

`∩[A006450(n+1)-2, A054799(n+1)]`
-/

namespace A094068.P10496644133704587531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P10496644133704587531

namespace A094068

/-- `∩[A006450(n+1)-2, A054799(n+1)]` -/
def P10496644133704587531.Spec : Prop :=
  ∀ n, (P10496644133704587531.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P9977282726594762246

`∩[A006450(n+1)-2, A124588(n+1)]`
-/

namespace A094068.P9977282726594762246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P9977282726594762246

namespace A094068

/-- `∩[A006450(n+1)-2, A124588(n+1)]` -/
def P9977282726594762246.Spec : Prop :=
  ∀ n, (P9977282726594762246.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P9784341144635752961

`∩[A054799(n+1), A175247(n+1)-2]`
-/

namespace A094068.P9784341144635752961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175247 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P9784341144635752961

namespace A094068

/-- `∩[A054799(n+1), A175247(n+1)-2]` -/
def P9784341144635752961.Spec : Prop :=
  ∀ n, (P9784341144635752961.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P6784880951093037714

`∩[A006450(n+1)-2, A238528(n+1)]`
-/

namespace A094068.P6784880951093037714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P6784880951093037714

namespace A094068

/-- `∩[A006450(n+1)-2, A238528(n+1)]` -/
def P6784880951093037714.Spec : Prop :=
  ∀ n, (P6784880951093037714.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P329225299894759022

`∩[A054799(n+1), A302592(n+1)-2]`
-/

namespace A094068.P329225299894759022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302592 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P329225299894759022

namespace A094068

/-- `∩[A054799(n+1), A302592(n+1)-2]` -/
def P329225299894759022.Spec : Prop :=
  ∀ n, (P329225299894759022.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P4487923794374640732

`∩[A054799(n+1), A302596(n+1)-2]`
-/

namespace A094068.P4487923794374640732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302596 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P4487923794374640732

namespace A094068

/-- `∩[A054799(n+1), A302596(n+1)-2]` -/
def P4487923794374640732.Spec : Prop :=
  ∀ n, (P4487923794374640732.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P11352900706860440102

`∩[A055003(n+1), A063700(n+1)]`
-/

namespace A094068.P11352900706860440102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P11352900706860440102

namespace A094068

/-- `∩[A055003(n+1), A063700(n+1)]` -/
def P11352900706860440102.Spec : Prop :=
  ∀ n, (P11352900706860440102.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P2482331140717254012

`∩[A063700(n+1), A175248(n+1)]`
-/

namespace A094068.P2482331140717254012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P2482331140717254012

namespace A094068

/-- `∩[A063700(n+1), A175248(n+1)]` -/
def P2482331140717254012.Spec : Prop :=
  ∀ n, (P2482331140717254012.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P16402630070440121273

`∩[A006450(n+1)-2, A063700(n+1)]`
-/

namespace A094068.P16402630070440121273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P16402630070440121273

namespace A094068

/-- `∩[A006450(n+1)-2, A063700(n+1)]` -/
def P16402630070440121273.Spec : Prop :=
  ∀ n, (P16402630070440121273.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P6688226628309869173

`∩[A063700(n+1), A175247(n+1)-2]`
-/

namespace A094068.P6688226628309869173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175247 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P6688226628309869173

namespace A094068

/-- `∩[A063700(n+1), A175247(n+1)-2]` -/
def P6688226628309869173.Spec : Prop :=
  ∀ n, (P6688226628309869173.a n : ℤ) = A094068 (n + 1)

end A094068

/-! ## A094068.P10997545585145105720

`∩[A063700(n+1), A302592(n+1)-2]`
-/

namespace A094068.P10997545585145105720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302592 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094068.P10997545585145105720

namespace A094068

/-- `∩[A063700(n+1), A302592(n+1)-2]` -/
def P10997545585145105720.Spec : Prop :=
  ∀ n, (P10997545585145105720.a n : ℤ) = A094068 (n + 1)

end A094068

/-!
# A094069: Prime(p)-4 for primes p such that prime(p) - 4 is prime.

The programs for A094069, the canonical program `A094069.P10196989370020764207` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094069 has offset 1).

The definition of A094069 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 778 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094069.P16461680486091533515

`∩[A029710(n+1), A055003(n+1)]`
-/

namespace A094069.P16461680486091533515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094069.P16461680486091533515

namespace A094069

/-- `∩[A029710(n+1), A055003(n+1)]` -/
def P16461680486091533515.Spec : Prop :=
  ∀ n, (P16461680486091533515.a n : ℤ) = A094069 (n + 1)

end A094069

/-! ## A094069.P2478338047078913058

`∩[A029710(n+1), A175248(n+1)]`
-/

namespace A094069.P2478338047078913058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094069.P2478338047078913058

namespace A094069

/-- `∩[A029710(n+1), A175248(n+1)]` -/
def P2478338047078913058.Spec : Prop :=
  ∀ n, (P2478338047078913058.a n : ℤ) = A094069 (n + 1)

end A094069

/-! ## A094069.P10196989370020764207

`p?[A006450(n+1)-4]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094069

/-- `p?[A006450(n+1)-4]` -/
def P10196989370020764207.Spec : Prop :=
  ∀ n, P10196989370020764207.a n = A094069 (n + 1)

theorem P10196989370020764207.correct : P10196989370020764207.Spec := by
  intro n
  simp only [A094069, Nat.add_sub_cancel]

end A094069

/-! ## A094069.P18071590873594898641

`p?[∑[A073131(n+1)]-1]`
-/

namespace A094069.P18071590873594898641
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073131 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P18071590873594898641

namespace A094069

/-- `p?[∑[A073131(n+1)]-1]` -/
def P18071590873594898641.Spec : Prop :=
  ∀ n, P18071590873594898641.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P3681303506676356461

`p?[A262021(n+1)-3+n]`
-/

namespace A094069.P3681303506676356461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262021 (n + 1) - 3 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P3681303506676356461

namespace A094069

/-- `p?[A262021(n+1)-3+n]` -/
def P3681303506676356461.Spec : Prop :=
  ∀ n, P3681303506676356461.a n = A094069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3681303506676356461.correct : P3681303506676356461.Spec := by
  intro n
  simp only [A094069, Nat.add_sub_cancel, A094069.P3681303506676356461.f1, A094069.P3681303506676356461.a, A094069.P10196989370020764207.f1, A094069.P10196989370020764207.a, A006450, A006450.P16445646407241112379.a, A262021, A262021.P13700072325175955136.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094069

/-! ## A094069.P6235993066352073832

`p?[A064988(A008578(n+1))-4]`
-/

namespace A094069.P6235993066352073832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064988 (A008578 (n + 1)).toNat - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P6235993066352073832

namespace A094069

/-- `p?[A064988(A008578(n+1))-4]` -/
def P6235993066352073832.Spec : Prop :=
  ∀ n, P6235993066352073832.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P5327903572044166241

`p?[A064988(A065091(n+1))-4]`
-/

namespace A094069.P5327903572044166241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064988 (A065091 (n + 1)).toNat - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P5327903572044166241

namespace A094069

/-- `p?[A064988(A065091(n+1))-4]` -/
def P5327903572044166241.Spec : Prop :=
  ∀ n, P5327903572044166241.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P993294006564874656

`p?[A156037(A156037(n+1)+1)-3]`
-/

namespace A094069.P993294006564874656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A156037 (n + 1) + 1).toNat - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P993294006564874656

namespace A094069

/-- `p?[A156037(A156037(n+1)+1)-3]` -/
def P993294006564874656.Spec : Prop :=
  ∀ n, P993294006564874656.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P1242679295109091066

`p?[A361707(p?[2*n+1])]`
-/

namespace A094069.P1242679295109091066
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361707 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P1242679295109091066

namespace A094069

/-- `p?[A361707(p?[2*n+1])]` -/
def P1242679295109091066.Spec : Prop :=
  ∀ n, P1242679295109091066.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P11715502452425616299

`p?[A361707(A000040(n+1))]`
-/

namespace A094069.P11715502452425616299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361707 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P11715502452425616299

namespace A094069

/-- `p?[A361707(A000040(n+1))]` -/
def P11715502452425616299.Spec : Prop :=
  ∀ n, P11715502452425616299.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P2339400647643660267

`p?[A040976(p?[A005408(n)])-2]`
-/

namespace A094069.P2339400647643660267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P2339400647643660267

namespace A094069

/-- `p?[A040976(p?[A005408(n)])-2]` -/
def P2339400647643660267.Spec : Prop :=
  ∀ n, P2339400647643660267.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P9679877038236448913

`p?[A040976(p?[A057717(n)])-2]`
-/

namespace A094069.P9679877038236448913
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057717 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P9679877038236448913

namespace A094069

/-- `p?[A040976(p?[A057717(n)])-2]` -/
def P9679877038236448913.Spec : Prop :=
  ∀ n, P9679877038236448913.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P5486471283638905383

`p?[A040976(p?[A352844(n)])-2]`
-/

namespace A094069.P5486471283638905383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352844 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P5486471283638905383

namespace A094069

/-- `p?[A040976(p?[A352844(n)])-2]` -/
def P5486471283638905383.Spec : Prop :=
  ∀ n, P5486471283638905383.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P14615358790802668915

`p?[A172367(A172367(n+1)+2)]`
-/

namespace A094069.P14615358790802668915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (A172367 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P14615358790802668915

namespace A094069

/-- `p?[A172367(A172367(n+1)+2)]` -/
def P14615358790802668915.Spec : Prop :=
  ∀ n, P14615358790802668915.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P9191716650120017634

`p?[A086801(A008578(n+2))-1]`
-/

namespace A094069.P9191716650120017634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (A008578 (n + 2)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P9191716650120017634

namespace A094069

/-- `p?[A086801(A008578(n+2))-1]` -/
def P9191716650120017634.Spec : Prop :=
  ∀ n, P9191716650120017634.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P9575476795175616069

`p?[A000040(eq[1, A328847(n)])-4]`
-/

namespace A094069.P9575476795175616069
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328847 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P9575476795175616069

namespace A094069

/-- `p?[A000040(eq[1, A328847(n)])-4]` -/
def P9575476795175616069.Spec : Prop :=
  ∀ n, P9575476795175616069.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P12395322214514767992

`p?[A000040(eq[3, A226602(n)])-4]`
-/

namespace A094069.P12395322214514767992
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226602 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P12395322214514767992

namespace A094069

/-- `p?[A000040(eq[3, A226602(n)])-4]` -/
def P12395322214514767992.Spec : Prop :=
  ∀ n, P12395322214514767992.a n = A094069 (n + 1)

end A094069

/-! ## A094069.P3974064194702612631

`p?[A006093(A006093(n+1)+1)-3]`
-/

namespace A094069.P3974064194702612631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A006093 (n + 1) + 1).toNat - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P3974064194702612631

namespace A094069

/-- `p?[A006093(A006093(n+1)+1)-3]` -/
def P3974064194702612631.Spec : Prop :=
  ∀ n, P3974064194702612631.a n = A094069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3974064194702612631.correct : P3974064194702612631.Spec := by
  intro n
  simp only [A094069, Nat.add_sub_cancel, A094069.P3974064194702612631.f1, A094069.P3974064194702612631.a, A094069.P10196989370020764207.f1, A094069.P10196989370020764207.a, A006093, A006093.P2906174024863549003.a, A006450, A006450.P16445646407241112379.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094069

/-! ## A094069.P5168563236948619461

`p?[A000040(n+1)-A305800(n+1)²]`
-/

namespace A094069.P5168563236948619461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A305800 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P5168563236948619461

namespace A094069

/-- `p?[A000040(n+1)-A305800(n+1)²]` -/
def P5168563236948619461.Spec : Prop :=
  ∀ n, P5168563236948619461.a n = A094069 (n + 1)

end A094069

/-!
# A094070: a(n) = A000085(n) * A000110(n).

The programs for A094070, there is no canonical definition to state claims against.
-/

/-! ## A094070.P11740323484683924267

`record[A095149(n)*A099020(n)]`
-/

namespace A094070.P11740323484683924267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 n * A099020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094070.P11740323484683924267

/-! ## A094070.P17476564311533896866

`record[A099020(n)*A108087(n)]`
-/

namespace A094070.P17476564311533896866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099020 n * A108087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094070.P17476564311533896866

/-! ## A094070.P15947812109162101681

`record[A099020(n)*A186020(n)]`
-/

namespace A094070.P15947812109162101681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099020 n * A186020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094070.P15947812109162101681

/-! ## A094070.P14093031387122742701

`record[A099020(n)*A212431(n)]`
-/

namespace A094070.P14093031387122742701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099020 n * A212431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094070.P14093031387122742701

/-! ## A094070.P5400517735687163868

`record[A095149(n)]*A000085(n+1)`
-/

namespace A094070.P5400517735687163868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A000085 (n + 1)

end

end A094070.P5400517735687163868

/-! ## A094070.P9229644335560564856

`A000085(n+1)*A000110(n+1)`
-/

namespace A094070.P9229644335560564856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 (n + 1) * A000110 (n + 1)

end

end A094070.P9229644335560564856

/-!
# A094071: Coefficients arising in combinatorial field theory.

The programs for A094071, there is no canonical definition to state claims against.
-/

/-! ## A094071.P8216623326392223277

`record[A275422(n)]*A190865(n+1)`
-/

namespace A094071.P8216623326392223277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A190865 (n + 1)

end

end A094071.P8216623326392223277

/-! ## A094071.P5076877137902119004

`A000110(n+1)*A190865(n+1)`
-/

namespace A094071.P5076877137902119004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (n + 1) * A190865 (n + 1)

end

end A094071.P5076877137902119004

/-! ## A094071.P4782891846194170989

`Δ[A005001(n+1)]*A190865(n+1)`
-/

namespace A094071.P4782891846194170989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005001 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A190865 (n + 1)

end

end A094071.P4782891846194170989

/-!
# A094072: Coefficients arising in combinatorial field theory.

The programs for A094072, there is no canonical definition to state claims against.
-/

/-! ## A094072.P4382733712149712453

`record[A123081(n)*A143398(n)]`
-/

namespace A094072.P4382733712149712453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123081 n * A143398 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094072.P4382733712149712453

/-! ## A094072.P16429120545948873891

`record[A143398(n)*A346520(n)]`
-/

namespace A094072.P16429120545948873891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143398 n * A346520 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094072.P16429120545948873891

/-! ## A094072.P13604984140191809790

`record[A143398(n)]*record[A343254(n)]`
-/

namespace A094072.P13604984140191809790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143398 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A094072.P13604984140191809790

/-! ## A094072.P10230189760183713155

`A000110(n+1)*A000248(n+1)`
-/

namespace A094072.P10230189760183713155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (n + 1) * A000248 (n + 1)

end

end A094072.P10230189760183713155

/-!
# A094073: Coefficients arising in combinatorial field theory.

The programs for A094073, there is no canonical definition to state claims against.
-/

/-! ## A094073.P6249980638965957784

`A000110(2*(n+1))*A009233(n+1)`
-/

namespace A094073.P6249980638965957784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (2 * (n + 1)) * A009233 (n + 1)

end

end A094073.P6249980638965957784

/-!
# A094074: Coefficients arising in combinatorial field theory.

The programs for A094074, there is no canonical definition to state claims against.
-/

/-! ## A094074.P6858506200667730006

`A001147(n)*A093620(n)`
-/

namespace A094074.P6858506200667730006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 n * A093620 n

end

end A094074.P6858506200667730006

/-! ## A094074.P14657083964854825870

`record[A005425(n)*A055634(n)]`
-/

namespace A094074.P14657083964854825870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005425 n * A055634 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094074.P14657083964854825870

/-! ## A094074.P18237315798807034340

`record[A005425(n)*A123023(n)]`
-/

namespace A094074.P18237315798807034340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005425 n * A123023 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094074.P18237315798807034340

/-! ## A094074.P8364284919661595913

`A001147(n)*A005425(2*n)`
-/

namespace A094074.P8364284919661595913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 n * A005425 (2 * n)

end

end A094074.P8364284919661595913

/-! ## A094074.P5751977148367973384

`record[∑[A238803(n)]*A055634(n)]`
-/

namespace A094074.P5751977148367973384
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238803 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A055634 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094074.P5751977148367973384

/-!
# A094075: Denominator of I(n)=integral_{x=0 to 1/n}(x^2-1)^3 dx.

The programs for A094075, the canonical program `A094075.P5392033714614851963` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094075 has offset 1).

The definition of A094075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094075.P5392033714614851963

`105*(n+1)^7`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094075

/-- `105*(n+1)^7` -/
def P5392033714614851963.Spec : Prop :=
  ∀ n, (P5392033714614851963.a n : ℤ) = A094075 (n + 1)

theorem P5392033714614851963.correct : P5392033714614851963.Spec := by
  intro n
  simp only [A094075, Nat.add_sub_cancel]

end A094075

/-!
# A094076: Smallest k such that prime(n) + 2^k is prime, or -1 if no such prime exists.

The programs for A094076, there is no canonical definition to state claims against.
-/

/-! ## A094076.P4876315754919918438

`A067760(A130290(n+1))-C(floor(n/2), n)`
-/

namespace A094076.P4876315754919918438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A130290 (n + 1)).toNat - (Nat.choose ⌊(n : ℚ) / 2⌋.toNat n : ℤ)

end

end A094076.P4876315754919918438

/-! ## A094076.P320560721975505351

`A067760(A102781(n+1))-A000007(n)`
-/

namespace A094076.P320560721975505351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A102781 (n + 1)).toNat - A000007 n

end

end A094076.P320560721975505351

/-! ## A094076.P6617240808160323796

`A067760(A130290(1+n))-A000007(n)`
-/

namespace A094076.P6617240808160323796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A130290 (1 + n)).toNat - A000007 n

end

end A094076.P6617240808160323796

/-! ## A094076.P12546851986794554279

`A057427(n)*A067760(A102781(n+1))`
-/

namespace A094076.P12546851986794554279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A067760 (A102781 (n + 1)).toNat

end

end A094076.P12546851986794554279

/-! ## A094076.P14233764744664662894

`A057427(n)*A067760(A130290(n+1))`
-/

namespace A094076.P14233764744664662894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A067760 (A130290 (n + 1)).toNat

end

end A094076.P14233764744664662894

/-! ## A094076.P12174353538616756930

`A067760(A102781(n+1))-val(A000040(n+1), 2)`
-/

namespace A094076.P12174353538616756930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A102781 (n + 1)).toNat - (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ)

end

end A094076.P12174353538616756930

/-! ## A094076.P1678311994605229224

`A067760(A130290(n+1))-val(A000040(n+1), 2)`
-/

namespace A094076.P1678311994605229224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A130290 (n + 1)).toNat - (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ)

end

end A094076.P1678311994605229224

/-! ## A094076.P5149830490847481367

`A000045(2-C(2, n+1))*A067760(A102781(n+1))`
-/

namespace A094076.P5149830490847481367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 - Nat.choose 2 (n + 1)) * A067760 (A102781 (n + 1)).toNat

end

end A094076.P5149830490847481367

/-! ## A094076.P15714693382100505395

`A008683(2*A000040(n+1))*A067760(A102781(n+1))`
-/

namespace A094076.P15714693382100505395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (2 * A000040 (n + 1)).toNat * A067760 (A102781 (n + 1)).toNat

end

end A094076.P15714693382100505395

/-! ## A094076.P12379356141268771170

`xor(A000007(2*n), A067760(A102781(n+1)))`
-/

namespace A094076.P12379356141268771170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (2 * n)) (A067760 (A102781 (n + 1)).toNat)

end

end A094076.P12379356141268771170

/-! ## A094076.P12630816581269389196

`xor(A000007(2*n), A067760(A130290(n+1)))`
-/

namespace A094076.P12630816581269389196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (2 * n)) (A067760 (A130290 (n + 1)).toNat)

end

end A094076.P12630816581269389196

/-! ## A094076.P734920339812019458

`A067760(A130290(n+1))-A008683((n+1)²)`
-/

namespace A094076.P734920339812019458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A130290 (n + 1)).toNat - A008683 ((n + 1) ^ 2)

end

end A094076.P734920339812019458

/-! ## A094076.P15402052694763621308

`A067760(A102781(n+1))+A008683(2*(n+1)²)`
-/

namespace A094076.P15402052694763621308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (A102781 (n + 1)).toNat + A008683 (2 * (n + 1) ^ 2)

end

end A094076.P15402052694763621308

/-! ## A094076.P4641878993512918879

`and(A067760(A130290(n+1)), A198277(n))`
-/

namespace A094076.P4641878993512918879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A067760 (A130290 (n + 1)).toNat) (A198277 n)

end

end A094076.P4641878993512918879

/-!
# A094077: a(1)=1 and, for n>1, a(n)=a(n-1)+n if n is even and a(n)=smallest positive integer which has not yet appeared in the sequence if n is odd.

The programs for A094077, there is no canonical definition to state claims against.
-/

/-! ## A094077.P4732831408739434399

`floor(∑[sqrt(2*(n+1)%2)+1])-(n+1)*(n+1)%2`
-/

namespace A094077.P4732831408739434399
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((2 * ((n + 1) % 2) : ℕ) : ℝ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ - (((n + 1) * ((n + 1) % 2) : ℕ) : ℤ)

end

end A094077.P4732831408739434399

/-! ## A094077.P6617092624021240359

`A188375(1+n)-C(xor(1, n), n)`
-/

namespace A094077.P6617092624021240359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188375 (1 + n) - (Nat.choose (Nat.xor 1 n) n : ℤ)

end

end A094077.P6617092624021240359

/-! ## A094077.P6029578277017859291

`A003152(or(1, n)+1)%lcm(2, n+2)`
-/

namespace A094077.P6029578277017859291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003152 (Nat.lor 1 n + 1)) (Nat.lcm 2 (n + 2) : ℤ)

end

end A094077.P6029578277017859291

/-! ## A094077.P7182805056858305719

`A187968(n+1)-∑[n*(-1)^n]`
-/

namespace A094077.P7182805056858305719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187968 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094077.P7182805056858305719

/-! ## A094077.P8951325476828327924

`A188375(n+1)-log2(gcd(2, n))*(n+1)`
-/

namespace A094077.P8951325476828327924
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A188375 (n + 1) : ℝ) - Real.logb 2 (Nat.gcd 2 n : ℝ) * (n + 1 : ℝ)

end

end A094077.P8951325476828327924

/-! ## A094077.P3602958068499543344

`A001951(∑[and(1, n+1)])+(n+1)*and(1, n)`
-/

namespace A094077.P3602958068499543344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (∑ j ∈ Finset.range (n + 1), f1 j) + ((n + 1) * Nat.land 1 n : ℤ)

end

end A094077.P3602958068499543344

/-! ## A094077.P7253074440299760984

`A194976(A057029(n+1))`
-/

namespace A094077.P7253074440299760984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194976 (A057029 (n + 1)).toNat

end

end A094077.P7253074440299760984

/-! ## A094077.P7999178694949103953

`A188375(n+1)-A193356(n+1)`
-/

namespace A094077.P7999178694949103953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188375 (n + 1) - A193356 (n + 1)

end

end A094077.P7999178694949103953

/-! ## A094077.P15277500400954192023

`A194921(A213399(n))`
-/

namespace A094077.P15277500400954192023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194921 (A213399 n).toNat

end

end A094077.P15277500400954192023

/-!
# A094079: Least hypotenuse of primitive Pythagorean triangle whose legs differ by A058529(n).

The programs for A094079, there is no canonical definition to state claims against.
-/

/-! ## A094079.P8781480080043601284

`A094142(n+1)-A094140(n+1)`
-/

namespace A094079.P8781480080043601284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094142 (n + 1) - A094140 (n + 1)

end

end A094079.P8781480080043601284

/-! ## A094079.P16345228276333616719

`A094142(1+n)+A001489(A094140(n+1))`
-/

namespace A094079.P16345228276333616719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094142 (1 + n) + A001489 (A094140 (n + 1)).toNat

end

end A094079.P16345228276333616719

/-! ## A094079.P14084435069898983538

`A094080(n+1)-2*A094140(n+1)`
-/

namespace A094079.P14084435069898983538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094080 (n + 1) - 2 * A094140 (n + 1)

end

end A094079.P14084435069898983538

/-! ## A094079.P1282862863459568525

`2*A094142(n+1)-A094080(n+1)`
-/

namespace A094079.P1282862863459568525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094142 (n + 1) - A094080 (n + 1)

end

end A094079.P1282862863459568525

/-! ## A094079.P9913214391969824972

`A094080(n+1)-A005843(A094140(n+1))`
-/

namespace A094079.P9913214391969824972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094080 (n + 1) - A005843 (A094140 (n + 1)).toNat

end

end A094079.P9913214391969824972

/-! ## A094079.P16046160966160520637

`A005843(A094142(n+1))-A094080(n+1)`
-/

namespace A094079.P16046160966160520637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A094142 (n + 1)).toNat - A094080 (n + 1)

end

end A094079.P16046160966160520637

/-!
# A094080: a(n)=sqrt(2*h^2 - d^2) where h=A094079 and d=A058529(n).

The programs for A094080, there is no canonical definition to state claims against.
-/

/-! ## A094080.P15016787830140899282

`A094142(1+n)+A094140(n+1)`
-/

namespace A094080.P15016787830140899282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094142 (1 + n) + A094140 (n + 1)

end

end A094080.P15016787830140899282

/-! ## A094080.P12845143667165275748

`A094079(n+1)+2*A094140(n+1)`
-/

namespace A094080.P12845143667165275748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094079 (n + 1) + 2 * A094140 (n + 1)

end

end A094080.P12845143667165275748

/-! ## A094080.P11363602169542341400

`2*A094142(n+1)-A094079(n+1)`
-/

namespace A094080.P11363602169542341400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094142 (n + 1) - A094079 (n + 1)

end

end A094080.P11363602169542341400

/-! ## A094080.P9359712341843614034

`A094079(n+1)+A005843(A094140(n+1))`
-/

namespace A094080.P9359712341843614034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094079 (n + 1) + A005843 (A094140 (n + 1)).toNat

end

end A094080.P9359712341843614034

/-! ## A094080.P15846840999192618905

`A005843(A094142(n+1))-A094079(n+1)`
-/

namespace A094080.P15846840999192618905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A094142 (n + 1)).toNat - A094079 (n + 1)

end

end A094080.P15846840999192618905

/-!
# A094081: Smallest integral ladder whose ends slide over the respective distances 1 and m=2*n+1 while slipping down along horizontal ground and vertical wall against which it leans.

The programs for A094081, the canonical program `A094081.P2338224348162489139` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094081 has offset 0).

The definition of A094081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094081.P7337957924594598567

`ogf((5+160x+438x^2+160x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A094081.P7337957924594598567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 160, 438, 160, 5] [1, -5, 10, -10, 5, -1] n

end

end A094081.P7337957924594598567

namespace A094081

/-- `ogf((5+160x+438x^2+160x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7337957924594598567.Spec : Prop :=
  ∀ n, P7337957924594598567.a n = A094081 n

/-- Found by the tactic `generating_function`. -/
theorem P7337957924594598567.correct : P7337957924594598567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094081, Nat.add_sub_cancel, A094081.P7337957924594598567.a, A094081.P2338224348162489139.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094081

/-! ## A094081.P2338224348162489139

`(2*n²+2*n+1)*(16*n²+16*n+5)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094081

/-- `(2*n²+2*n+1)*(16*n²+16*n+5)` -/
def P2338224348162489139.Spec : Prop :=
  ∀ n, (P2338224348162489139.a n : ℤ) = A094081 n

theorem P2338224348162489139.correct : P2338224348162489139.Spec := by
  intro n
  simp only [A094081]

end A094081

/-! ## A094081.P3115238728915986911

`A267682(2*n+1)²+A054552(n+1)²`
-/

namespace A094081.P3115238728915986911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267682 (2 * n + 1) ^ 2 + A054552 (n + 1) ^ 2

end

end A094081.P3115238728915986911

namespace A094081

/-- `A267682(2*n+1)²+A054552(n+1)²` -/
def P3115238728915986911.Spec : Prop :=
  ∀ n, P3115238728915986911.a n = A094081 n

end A094081

/-! ## A094081.P5975405980508167563

`A002522(2*n+1)*A053755(2*n+1)/2`
-/

namespace A094081.P5975405980508167563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002522 (2 * n + 1) * A053755 (2 * n + 1) : ℚ) / 2

end

end A094081.P5975405980508167563

namespace A094081

/-- `A002522(2*n+1)*A053755(2*n+1)/2` -/
def P5975405980508167563.Spec : Prop :=
  ∀ n, P5975405980508167563.a n = (A094081 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5975405980508167563.correct : P5975405980508167563.Spec := by
  intro n
  simp only [A094081, Nat.add_sub_cancel, A094081.P5975405980508167563.a, A094081.P2338224348162489139.a, A002522, A002522.P3778392011853271743.a, A053755, A053755.P11748163540145338459.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094081

/-! ## A094081.P17671529815692156151

`A053755(2*n+1)*A081346(2*n+1)/2`
-/

namespace A094081.P17671529815692156151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053755 (2 * n + 1) * A081346 (2 * n + 1) : ℚ) / 2

end

end A094081.P17671529815692156151

namespace A094081

/-- `A053755(2*n+1)*A081346(2*n+1)/2` -/
def P17671529815692156151.Spec : Prop :=
  ∀ n, P17671529815692156151.a n = (A094081 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17671529815692156151.correct : P17671529815692156151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094081] [A094081.P17671529815692156151.a, A094081.P2338224348162489139.a] [A053755, A053755.P11748163540145338459.a, A081346, A081346.P12676872757587478313.a]

end A094081

/-! ## A094081.P7648882333276757435

`A174114(2*n+1)²+A174114(2*(n+1))²`
-/

namespace A094081.P7648882333276757435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174114 (2 * n + 1) ^ 2 + A174114 (2 * (n + 1)) ^ 2

end

end A094081.P7648882333276757435

namespace A094081

/-- `A174114(2*n+1)²+A174114(2*(n+1))²` -/
def P7648882333276757435.Spec : Prop :=
  ∀ n, P7648882333276757435.a n = A094081 n

end A094081

/-! ## A094081.P12483606791383518533

`A139273((n+1)²+n²)`
-/

namespace A094081.P12483606791383518533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139273 ((n + 1) ^ 2 + n ^ 2)

end

end A094081.P12483606791383518533

namespace A094081

/-- `A139273((n+1)²+n²)` -/
def P12483606791383518533.Spec : Prop :=
  ∀ n, P12483606791383518533.a n = A094081 n

/-- Found by the tactic `unfold_references`. -/
theorem P12483606791383518533.correct : P12483606791383518533.Spec := by
  intro n
  simp only [A094081, Nat.add_sub_cancel, A094081.P12483606791383518533.a, A094081.P2338224348162489139.a, A139273, A139273.P14013562454579091989.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094081

/-! ## A094081.P3755939374533846170

`A195241(A051890(n+1))+A051890(n+1)`
-/

namespace A094081.P3755939374533846170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195241 (A051890 (n + 1)).toNat + A051890 (n + 1)

end

end A094081.P3755939374533846170

namespace A094081

/-- `A195241(A051890(n+1))+A051890(n+1)` -/
def P3755939374533846170.Spec : Prop :=
  ∀ n, P3755939374533846170.a n = A094081 n

end A094081

/-! ## A094081.P17891527263200046822

`A139595(Δ[n²]²)`
-/

namespace A094081.P17891527263200046822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139595 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2).toNat

end

end A094081.P17891527263200046822

namespace A094081

/-- `A139595(Δ[n²]²)` -/
def P17891527263200046822.Spec : Prop :=
  ∀ n, P17891527263200046822.a n = A094081 n

end A094081

/-! ## A094081.P7274863853540713099

`A274681(A069894(n))`
-/

namespace A094081.P7274863853540713099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274681 (A069894 n).toNat

end

end A094081.P7274863853540713099

namespace A094081

/-- `A274681(A069894(n))` -/
def P7274863853540713099.Spec : Prop :=
  ∀ n, P7274863853540713099.a n = A094081 n

end A094081

/-!
# A094083: Numerators of ratio of sides of n-th triple of rectangles of unit area sum around a triangle.

The programs for A094083, the canonical program `A094083.P6425279865042461791` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094083 has offset 1).

The definition of A094083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094083.P17480550149537048429

`A380910(n)²`
-/

namespace A094083.P17480550149537048429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380910 n ^ 2

end

end A094083.P17480550149537048429

namespace A094083

/-- `A380910(n)²` -/
def P17480550149537048429.Spec : Prop :=
  ∀ n, P17480550149537048429.a n = A094083 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17480550149537048429.correct : P17480550149537048429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094083] [A094083.P17480550149537048429.a, A094083.P6425279865042461791.a] [A004730, A004730.P1125278465444381569.a, A380910, A380910.P6919724403864687655.a, A138364, A138364.P9887947875911683220.a, A380909, A380909.P658941744693780821.a, A006882, A006882.P4505634677935663530.a, A095987, A095987.P7585680597754048457.a, A097331, A097331.P4426990625459901142.a, A208355, A208355.P6360215552861429744.a]

end A094083

/-! ## A094083.P6425279865042461791

`A004730(abs(1-n))²`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A094083

/-- `A004730(abs(1-n))²` -/
def P6425279865042461791.Spec : Prop :=
  ∀ n, P6425279865042461791.a n = A094083 (n + 1)

theorem P6425279865042461791.correct : P6425279865042461791.Spec := by
  intro n
  simp only [A094083, Nat.add_sub_cancel]

end A094083

/-! ## A094083.P6692379274157094781

`(lcm(2, A036069(n))/2)²`
-/

namespace A094083.P6692379274157094781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Int.lcm 2 (A036069 n) : ℚ) / 2) ^ 2

end

end A094083.P6692379274157094781

namespace A094083

/-- `(lcm(2, A036069(n))/2)²` -/
def P6692379274157094781.Spec : Prop :=
  ∀ n, P6692379274157094781.a n = (A094083 (n + 1) : ℚ)

end A094083

/-! ## A094083.P2420951537216809379

`A380910(A028310(n))^2`
-/

namespace A094083.P2420951537216809379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380910 (A028310 n).toNat ^ 2

end

end A094083.P2420951537216809379

namespace A094083

/-- `A380910(A028310(n))^2` -/
def P2420951537216809379.Spec : Prop :=
  ∀ n, P2420951537216809379.a n = A094083 (n + 1)

end A094083

/-! ## A094083.P15073326524206686899

`A004730(abs(A023443(n)))^2`
-/

namespace A094083.P15073326524206686899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004730 |A023443 n|.toNat ^ 2

end

end A094083.P15073326524206686899

namespace A094083

/-- `A004730(abs(A023443(n)))^2` -/
def P15073326524206686899.Spec : Prop :=
  ∀ n, P15073326524206686899.a n = A094083 (n + 1)

end A094083

/-! ## A094083.P392997005489154043

`gcd(A095159(n+1), A380949(n))`
-/

namespace A094083.P392997005489154043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A095159 (n + 1)) (A380949 n)

end

end A094083.P392997005489154043

namespace A094083

/-- `gcd(A095159(n+1), A380949(n))` -/
def P392997005489154043.Spec : Prop :=
  ∀ n, (P392997005489154043.a n : ℤ) = A094083 (n + 1)

end A094083

/-!
# A094084: Denominators associated with A094083.

The programs for A094084, the canonical program `A094084.P6878577591071239253` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094084 has offset 1).

The definition of A094084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094084.P6457076290790448287

`∑[-a(n-1)]*A004731(n+1)²` with `a(0)=1, a(1)=2`
-/

namespace A094084.P6457076290790448287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A004731 (n + 1) ^ 2

end

end A094084.P6457076290790448287

namespace A094084

/-- `∑[-a(n-1)]*A004731(n+1)²` -/
def P6457076290790448287.Spec : Prop :=
  ∀ n, P6457076290790448287.a n = A094084 (n + 1)

end A094084

/-! ## A094084.P6878577591071239253

`A004731(1+n)²*A010684(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A094084

/-- `A004731(1+n)²*A010684(n)` -/
def P6878577591071239253.Spec : Prop :=
  ∀ n, P6878577591071239253.a n = A094084 (n + 1)

theorem P6878577591071239253.correct : P6878577591071239253.Spec := by
  intro n
  simp only [A094084, Nat.add_sub_cancel]

end A094084

/-! ## A094084.P9038384721160661304

`(A010673(n)+1)*A004731(n+1)²`
-/

namespace A094084.P9038384721160661304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010673 n + 1) * A004731 (n + 1) ^ 2

end

end A094084.P9038384721160661304

namespace A094084

/-- `(A010673(n)+1)*A004731(n+1)²` -/
def P9038384721160661304.Spec : Prop :=
  ∀ n, P9038384721160661304.a n = A094084 (n + 1)

end A094084

/-! ## A094084.P17441367530628731459

`A004731(n+1)²*A010873(2*n+1)`
-/

namespace A094084.P17441367530628731459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004731 (n + 1) ^ 2 * A010873 (2 * n + 1)

end

end A094084.P17441367530628731459

namespace A094084

/-- `A004731(n+1)²*A010873(2*n+1)` -/
def P17441367530628731459.Spec : Prop :=
  ∀ n, P17441367530628731459.a n = A094084 (n + 1)

end A094084

/-! ## A094084.P16888140505770498648

`A004731(n+1)²*A141459(A020639(n+1))`
-/

namespace A094084.P16888140505770498648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004731 (n + 1) ^ 2 * A141459 (A020639 (n + 1)).toNat

end

end A094084.P16888140505770498648

namespace A094084

/-- `A004731(n+1)²*A141459(A020639(n+1))` -/
def P16888140505770498648.Spec : Prop :=
  ∀ n, P16888140505770498648.a n = A094084 (n + 1)

end A094084

/-!
# A094085: Denominator of (3*2^(n-1) - 1)*integral_{x=0 to 1/(4^n)}1-sqrt x dx.

The programs for A094085, the canonical program `A094085.P17125833030516716515` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094085 has offset 1).

The definition of A094085 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 110 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094085.P17125833030516716515

`8*a(n-1)` with `a(0)=3, a(1)=96`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094085

/-- `8*a(n-1)` -/
def P17125833030516716515.Spec : Prop :=
  ∀ n, (P17125833030516716515.a n : ℤ) = A094085 (n + 1)

theorem P17125833030516716515.correct : P17125833030516716515.Spec := by
  intro n
  simp only [A094085, Nat.add_sub_cancel]

end A094085

/-! ## A094085.P5819863838180542505

`abs(∏[-a(n-1)])` with `a(0)=3, a(1)=32, a(2)=8`
-/

namespace A094085.P5819863838180542505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 32, 8] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A094085.P5819863838180542505

namespace A094085

/-- `abs(∏[-a(n-1)])` -/
def P5819863838180542505.Spec : Prop :=
  ∀ n, P5819863838180542505.a n = A094085 (n + 1)

end A094085

/-! ## A094085.P10739919917141632142

`3*record[((n-3)%3)^n]`
-/

namespace A094085.P10739919917141632142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 3) 3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094085.P10739919917141632142

namespace A094085

/-- `3*record[((n-3)%3)^n]` -/
def P10739919917141632142.Spec : Prop :=
  ∀ n, P10739919917141632142.a n = A094085 (n + 1)

end A094085

/-! ## A094085.P7548825442648293146

`lcm(2*a(floor(n/2)), 4*8^n)` with `a(0)=3`
-/

namespace A094085.P7548825442648293146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lcm (2 * a ⌊(n : ℚ) / 2⌋.toNat) (4 * 8 ^ n)

end

end A094085.P7548825442648293146

namespace A094085

/-- `lcm(2*a(floor(n/2)), 4*8^n)` -/
def P7548825442648293146.Spec : Prop :=
  ∀ n, (P7548825442648293146.a n : ℤ) = A094085 (n + 1)

end A094085

/-! ## A094085.P7104513756955309613

`3*A132479(3*n)`
-/

namespace A094085.P7104513756955309613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A132479 (3 * n)

end

end A094085.P7104513756955309613

namespace A094085

/-- `3*A132479(3*n)` -/
def P7104513756955309613.Spec : Prop :=
  ∀ n, P7104513756955309613.a n = A094085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7104513756955309613.correct : P7104513756955309613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094085] [A094085.P7104513756955309613.a, A094085.P17125833030516716515.a] [A132479, A132479.P8317947608057834265.a]

end A094085

/-! ## A094085.P9710643258870596741

`3*A146541(3*n)`
-/

namespace A094085.P9710643258870596741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A146541 (3 * n)

end

end A094085.P9710643258870596741

namespace A094085

/-- `3*A146541(3*n)` -/
def P9710643258870596741.Spec : Prop :=
  ∀ n, P9710643258870596741.a n = A094085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9710643258870596741.correct : P9710643258870596741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094085] [A094085.P9710643258870596741.a, A094085.P17125833030516716515.a] [A146541, A146541.P409439072290511295.a]

end A094085

/-! ## A094085.P17012635145171786766

`A112033(A008458(n))`
-/

namespace A094085.P17012635145171786766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112033 (A008458 n).toNat

end

end A094085.P17012635145171786766

namespace A094085

/-- `A112033(A008458(n))` -/
def P17012635145171786766.Spec : Prop :=
  ∀ n, P17012635145171786766.a n = A094085 (n + 1)

end A094085

/-! ## A094085.P3770040954684675938

`A206917(A130773(n+1))`
-/

namespace A094085.P3770040954684675938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206917 (A130773 (n + 1)).toNat

end

end A094085.P3770040954684675938

namespace A094085

/-- `A206917(A130773(n+1))` -/
def P3770040954684675938.Spec : Prop :=
  ∀ n, P3770040954684675938.a n = A094085 (n + 1)

end A094085

/-! ## A094085.P9536179883416314710

`A146541(n)*A164346(n)`
-/

namespace A094085.P9536179883416314710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146541 n * A164346 n

end

end A094085.P9536179883416314710

namespace A094085

/-- `A146541(n)*A164346(n)` -/
def P9536179883416314710.Spec : Prop :=
  ∀ n, P9536179883416314710.a n = A094085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9536179883416314710.correct : P9536179883416314710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094085] [A094085.P9536179883416314710.a, A094085.P17125833030516716515.a] [A146541, A146541.P409439072290511295.a, A164346, A164346.P15391135698532929339.a]

end A094085

/-! ## A094085.P9902681388029564019

`A151821(n+1)*A151821(n+1)*A007283(n)`
-/

namespace A094085.P9902681388029564019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (n + 1) * A151821 (n + 1) * A007283 n

end

end A094085.P9902681388029564019

namespace A094085

/-- `A151821(n+1)*A151821(n+1)*A007283(n)` -/
def P9902681388029564019.Spec : Prop :=
  ∀ n, P9902681388029564019.a n = A094085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9902681388029564019.correct : P9902681388029564019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094085] [A094085.P9902681388029564019.a, A094085.P17125833030516716515.a] [A007283, A007283.P7218590649391847614.a, A151821, A151821.P6425832466505603123.a]

end A094085

/-! ## A094085.P1395906384876315135

`A003945(n+1)*A151821(n+1)*A151821(n+1)`
-/

namespace A094085.P1395906384876315135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 (n + 1) * A151821 (n + 1) * A151821 (n + 1)

end

end A094085.P1395906384876315135

namespace A094085

/-- `A003945(n+1)*A151821(n+1)*A151821(n+1)` -/
def P1395906384876315135.Spec : Prop :=
  ∀ n, P1395906384876315135.a n = A094085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1395906384876315135.correct : P1395906384876315135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094085] [A094085.P1395906384876315135.a, A094085.P17125833030516716515.a] [A003945, A003945.P12788170286662564492.a, A151821, A151821.P6425832466505603123.a]

end A094085

/-!
# A094087: Domination number of the Cartesian product of two n-cycles.

The programs for A094087, there is no canonical definition to state claims against.
-/

/-! ## A094087.P11715811130973251534

`record[gcd(A001597(n+1), A400134(n+2))]`
-/

namespace A094087.P11715811130973251534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001597 (n + 1)) (A400134 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094087.P11715811130973251534

/-!
# A094088: E.g.f. 1/(2-cosh(x)) (even coefficients).

The programs for A094088, there is no canonical definition to state claims against.
-/

/-! ## A094088.P3967372354820867958

`A336012(2*n)`
-/

namespace A094088.P3967372354820867958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336012 (2 * n)

end

end A094088.P3967372354820867958

/-! ## A094088.P15080206409131923129

`A375381(2*n)`
-/

namespace A094088.P15080206409131923129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375381 (2 * n)

end

end A094088.P15080206409131923129

/-! ## A094088.P3878785603150059356

`A327034(2*n)/(A062157(n)²+1)`
-/

namespace A094088.P3878785603150059356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327034 (2 * n) : ℚ) / (A062157 n ^ 2 + 1 : ℚ)

end

end A094088.P3878785603150059356

/-! ## A094088.P5344798835142815091

`A362586(∑[n])`
-/

namespace A094088.P5344798835142815091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362586 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A094088.P5344798835142815091

/-!
# A094089: E.g.f.: exp(-1)*Sum((1+2*x)^binomial(n,2)/n!, n=0..infinity).

The programs for A094089, there is no canonical definition to state claims against.
-/

/-! ## A094089.P10859586559803036419

`∑[A284955(n!²)]-n`
-/

namespace A094089.P10859586559803036419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284955 (Nat.factorial n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A094089.P10859586559803036419

/-!
# A094091: a(1) = 0; for n>0, a(n) = smaller of 0 and 1 such that we avoid the property that, for some i and j in the range S = 2 <= i < j <= n/2, a(i) ... a(2i) is a subsequence of a(j) ... a(2j).

The programs for A094091, there is no canonical definition to state claims against.
-/

/-! ## A094091.P6110476760646095710

`A073743(n+4)%2`
-/

namespace A094091.P6110476760646095710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073743 (n + 4 + 1)) 2

end

end A094091.P6110476760646095710

/-! ## A094091.P14288447024317206317

`and(4, A231880(n))/4`
-/

namespace A094091.P14288447024317206317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land 4 (A231880 n) : ℚ) / 4

end

end A094091.P14288447024317206317

/-! ## A094091.P3960458046431653216

`dr(A001744(n+1))%2`
-/

namespace A094091.P3960458046431653216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A001744 (n + 1)) % 2

end

end A094091.P3960458046431653216

/-! ## A094091.P12894516777292031828

`char[A288427(n+5)-3]`
-/

namespace A094091.P12894516777292031828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288427 (n + 5) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A094091.P12894516777292031828

/-! ## A094091.P17213778566702120089

`char[A165597(2*(n+2))+n]`
-/

namespace A094091.P17213778566702120089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165597 (2 * (n + 2)) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A094091.P17213778566702120089

/-!
# A094092: a(n) = floor(sqrt(n)^sqrt(n)).

The programs for A094092, there is no canonical definition to state claims against.
-/

/-! ## A094092.P3326947292684930051

`A094093(1+n)-Δ[A028391(n)]`
-/

namespace A094092.P3326947292684930051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094093 (1 + n) - (f1 (n + 1) - f1 n)

end

end A094092.P3326947292684930051

/-! ## A094092.P17129458022079696314

`A094093(n+1)-A049240(n+1)`
-/

namespace A094092.P17129458022079696314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094093 (n + 1) - A049240 (n + 1)

end

end A094092.P17129458022079696314

/-! ## A094092.P16638280423328401141

`A094093(n+1)+A057428(A277707(n+1))`
-/

namespace A094092.P16638280423328401141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094093 (n + 1) + A057428 (A277707 (n + 1)).toNat

end

end A094092.P16638280423328401141

/-! ## A094092.P13880641300426497369

`A094093(n+1)-A060576(A007913(n+1))`
-/

namespace A094092.P13880641300426497369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094093 (n + 1) - A060576 (A007913 (n + 1)).toNat

end

end A094092.P13880641300426497369

/-! ## A094092.P7954936527121706551

`floor(sqrt((n+1)^sqrt(n+1)))`
-/

namespace A094092.P7954936527121706551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((n + 1 : ℝ) ^ (Real.sqrt (n + 1 : ℝ)))⌋

end

end A094092.P7954936527121706551

/-! ## A094092.P572894742466965899

`ceil(sqrt((n+1)^sqrt(n+1)))-A068717(n+1)²`
-/

namespace A094092.P572894742466965899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((n + 1 : ℝ) ^ (Real.sqrt (n + 1 : ℝ)))⌉ - A068717 (n + 1) ^ 2

end

end A094092.P572894742466965899

/-! ## A094092.P14518930279947569756

`A094093(n+1)-A000035(A007445(n+1))`
-/

namespace A094092.P14518930279947569756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094093 (n + 1) - A000035 (A007445 (n + 1)).toNat

end

end A094092.P14518930279947569756

/-!
# A094093: a(n) = ceiling((sqrt n)^(sqrt n)).

The programs for A094093, there is no canonical definition to state claims against.
-/

/-! ## A094093.P5426788929306786927

`A094092(1+n)+Δ[A028391(n)]`
-/

namespace A094093.P5426788929306786927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094092 (1 + n) + (f1 (n + 1) - f1 n)

end

end A094093.P5426788929306786927

/-! ## A094093.P12129539819847478635

`A094092(1+n)+A049240(n+1)`
-/

namespace A094093.P12129539819847478635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094092 (1 + n) + A049240 (n + 1)

end

end A094093.P12129539819847478635

/-! ## A094093.P10342229065332288838

`ceil(sqrt((n+1)^sqrt(n+1)))`
-/

namespace A094093.P10342229065332288838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((n + 1 : ℝ) ^ (Real.sqrt (n + 1 : ℝ)))⌉

end

end A094093.P10342229065332288838

/-! ## A094093.P6369170918697376310

`floor(A049240(n+1)+sqrt(A066641(n+1)))`
-/

namespace A094093.P6369170918697376310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A049240 (n + 1) : ℝ) + Real.sqrt (A066641 (n + 1) : ℝ)⌋

end

end A094093.P6369170918697376310

/-! ## A094093.P17612664270025252774

`A094092(n+1)+A000035(A007445(n+1))`
-/

namespace A094093.P17612664270025252774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094092 (n + 1) + A000035 (A007445 (n + 1)).toNat

end

end A094093.P17612664270025252774

/-!
# A094094: Define x[1]...x[n] by the equations Sum_{j=1..n} x[j]^i = i, i=1..n; a(n) = n! * Sum_{j=1..n} x[j]^(n+1).

The programs for A094094, there is no canonical definition to state claims against.
-/

/-! ## A094094.P437357103440766009

`A293116(n+2)+(n+2)!`
-/

namespace A094094.P437357103440766009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293116 (n + 2) + (Nat.factorial (n + 2) : ℤ)

end

end A094094.P437357103440766009

/-! ## A094094.P3129832458815397151

`A293116(n+2)+A000142(n+2)`
-/

namespace A094094.P3129832458815397151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293116 (n + 2) + A000142 (n + 2)

end

end A094094.P3129832458815397151

/-! ## A094094.P13869788555132267065

`A334561((n+1)²+(n+2)²)`
-/

namespace A094094.P13869788555132267065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334561 ((n + 1) ^ 2 + (n + 2) ^ 2)

end

end A094094.P13869788555132267065

/-! ## A094094.P6128599565841728814

`record[A334561(∑[A008624(n)])]`
-/

namespace A094094.P6128599565841728814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334561 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094094.P6128599565841728814

/-! ## A094094.P11057024435398374449

`record[A293530(2*n²)]`
-/

namespace A094094.P11057024435398374449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293530 (2 * n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094094.P11057024435398374449

/-!
# A094096: Min{m: n = Sum((m mod (1+k*L(n)!))*2^(k-1): 1<=k<=L(n))}, where L(n) = length of binary representation of n, cf. A070939, A000142.

The programs for A094096, there is no canonical definition to state claims against.
-/

/-! ## A094096.P17474247799295225701

`A110353(A133444(n*A139351(n)))`
-/

namespace A094096.P17474247799295225701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110353 (A133444 ((n : ℤ) * A139351 n).toNat).toNat

end

end A094096.P17474247799295225701

/-!
# A094097: Number of divisor chains of length n which begin with n ("anchored" divisor chains).

The programs for A094097, there is no canonical definition to state claims against.
-/

/-! ## A094097.P887925950975786333

`A093323(∑[1+n])`
-/

namespace A094097.P887925950975786333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093323 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A094097.P887925950975786333

/-!
# A094098: Number of divisor chains of length n in which the first term is a divisor of n(n+1)/2 ("cyclic" divisor chains).

The programs for A094098, there is no canonical definition to state claims against.
-/

/-! ## A094098.P10594613240303399821

`A179751(C(n%or(1, n), ceil(n/2)))`
-/

namespace A094098.P10594613240303399821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179751 (Nat.choose (n % Nat.lor 1 n) ⌈(n : ℚ) / 2⌉.toNat)

end

end A094098.P10594613240303399821

/-! ## A094098.P17005731204514998311

`∑[n+1]%(n+2)-A011697(2^n)`
-/

namespace A094098.P17005731204514998311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 2) : ℕ) : ℤ) - A011697 (2 ^ n)

end

end A094098.P17005731204514998311

/-! ## A094098.P10919848689137030210

`A000120(C(A000593(n+1), lcm(2, n+2)/2))`
-/

namespace A094098.P10919848689137030210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose (A000593 (n + 1)).toNat (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 2) : ℚ) / 2)).toNat)

end

end A094098.P10919848689137030210

/-! ## A094098.P10845698587137722167

`A215883(A286506(n+1))`
-/

namespace A094098.P10845698587137722167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215883 (A286506 (n + 1)).toNat

end

end A094098.P10845698587137722167

/-! ## A094098.P6300953652322388025

`A215883(A286406(n+1))`
-/

namespace A094098.P6300953652322388025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215883 (A286406 (n + 1)).toNat

end

end A094098.P6300953652322388025

/-!
# A094099: Number of divisor chains of length 2n+1 which are both cyclic and anchored.

The programs for A094099, there is no canonical definition to state claims against.
-/

/-! ## A094099.P15736119056574955287

`A094097(2*n+1)`
-/

namespace A094099.P15736119056574955287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094097 (2 * n + 1)

end

end A094099.P15736119056574955287

/-! ## A094099.P12593931275744091201

`A093323((n+1)*Δ[n²])`
-/

namespace A094099.P12593931275744091201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093323 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A094099.P12593931275744091201

