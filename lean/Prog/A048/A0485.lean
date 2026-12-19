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
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A048500: a(n) = 2^(n-1)*(7*n-12) + 7.

The programs for A048500, the canonical program `A048500.P14690285155973139423` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048500 has offset 0).

The definition of A048500 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048500.anchor (n : ℕ) : (A048500 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((7 * n : ℤ) - 12 : ℚ) + 7` in `Proof.A048.A048500`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048500.P14690285155973139423

`2^(n-1)*(7*n-12)+7`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048500

/-- `2^(n-1)*(7*n-12)+7` -/
def P14690285155973139423.Spec : Prop :=
  ∀ n, P14690285155973139423.a n = (A048500 n : ℚ)

end A048500

/-! ## A048500.P4406825310728161718

`ogf((1-3x+9x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048500.P4406825310728161718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 9] [1, -5, 8, -4] n

end

end A048500.P4406825310728161718

namespace A048500

/-- `ogf((1-3x+9x^2)/(1-5x+8x^2-4x^3))` -/
def P4406825310728161718.Spec : Prop :=
  ∀ n, P4406825310728161718.a n = A048500 n

end A048500

/-! ## A048500.P11204122121516741802

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=11`
-/

namespace A048500.P11204122121516741802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 11] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048500.P11204122121516741802

namespace A048500

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P11204122121516741802.Spec : Prop :=
  ∀ n, P11204122121516741802.a n = A048500 n

end A048500

/-! ## A048500.P8442626753125435611

`∑[ogf((1-3x+9x^2)/(1-4x+4x^2))]`
-/

namespace A048500.P8442626753125435611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 9] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048500.P8442626753125435611

namespace A048500

/-- `∑[ogf((1-3x+9x^2)/(1-4x+4x^2))]` -/
def P8442626753125435611.Spec : Prop :=
  ∀ n, P8442626753125435611.a n = A048500 n

end A048500

/-! ## A048500.P9742174090808842144

`4*(a(n-1)-a(n-2))+7` with `a(0)=1, a(1)=2`
-/

namespace A048500.P9742174090808842144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 7

end

end A048500.P9742174090808842144

namespace A048500

/-- `4*(a(n-1)-a(n-2))+7` -/
def P9742174090808842144.Spec : Prop :=
  ∀ n, P9742174090808842144.a n = A048500 n

end A048500

/-! ## A048500.P13180506702263165001

`7-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A048500.P13180506702263165001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  7 - 4 * (a (n - 2) - a (n - 1))

end

end A048500.P13180506702263165001

namespace A048500

/-- `7-4*(a(n-2)-a(n-1))` -/
def P13180506702263165001.Spec : Prop :=
  ∀ n, P13180506702263165001.a n = A048500 n

end A048500

/-! ## A048500.P14090499353282785163

`(A048501(n)+A048499(n))/2`
-/

namespace A048500.P14090499353282785163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048501 n + A048499 n : ℚ) / 2

end

end A048500.P14090499353282785163

namespace A048500

/-- `(A048501(n)+A048499(n))/2` -/
def P14090499353282785163.Spec : Prop :=
  ∀ n, P14090499353282785163.a n = (A048500 n : ℚ)

end A048500

/-! ## A048500.P1062464285868555004

`(A048502(n)+A048498(n))/2`
-/

namespace A048500.P1062464285868555004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048502 n + A048498 n : ℚ) / 2

end

end A048500.P1062464285868555004

namespace A048500

/-- `(A048502(n)+A048498(n))/2` -/
def P1062464285868555004.Spec : Prop :=
  ∀ n, P1062464285868555004.a n = (A048500 n : ℚ)

end A048500

/-! ## A048500.P11400774283611692473

`A048494(eq[6, A002262(n)])`
-/

namespace A048500.P11400774283611692473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048500.P11400774283611692473

namespace A048500

/-- `A048494(eq[6, A002262(n)])` -/
def P11400774283611692473.Spec : Prop :=
  ∀ n, P11400774283611692473.a n = A048500 n

end A048500

/-!
# A048501: a(n) = 2^(n-1)*(8*n-14) + 8.

The programs for A048501, the canonical program `A048501.P10291390508317095551` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048501 has offset 0).

The definition of A048501 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n-1)*(8*n-14)+8` (program `A048501.P4603674595961243869`, by `A048501.P4603674595961243869.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048501.P6825532366616757506

`ogf((1-3x+10x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048501.P6825532366616757506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 10] [1, -5, 8, -4] n

end

end A048501.P6825532366616757506

namespace A048501

/-- `ogf((1-3x+10x^2)/(1-5x+8x^2-4x^3))` -/
def P6825532366616757506.Spec : Prop :=
  ∀ n, P6825532366616757506.a n = A048501 n

/-- Found by the tactic `generating_function`. -/
theorem P6825532366616757506.correct : P6825532366616757506.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048501, Nat.add_sub_cancel, A048501.P6825532366616757506.a, A048501.P10291390508317095551.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048501

/-! ## A048501.P4603674595961243869

`2^(n-1)*(8*n-14)+8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048501.P4603674595961243869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((8 * n : ℤ) - 14 : ℚ) + 8

end

end A048501.P4603674595961243869

namespace A048501

/-- `2^(n-1)*(8*n-14)+8` -/
def P4603674595961243869.Spec : Prop :=
  ∀ n, P4603674595961243869.a n = (A048501 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4603674595961243869.correct : P4603674595961243869.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048501, Nat.add_sub_cancel, A048501.P4603674595961243869.a, A048501.P10291390508317095551.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048501, Nat.add_sub_cancel, A048501.P4603674595961243869.a, A048501.P10291390508317095551.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048501

/-! ## A048501.P10992435911689519915

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=12`
-/

namespace A048501.P10992435911689519915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 12] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048501.P10992435911689519915

namespace A048501

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P10992435911689519915.Spec : Prop :=
  ∀ n, P10992435911689519915.a n = A048501 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10992435911689519915.correct : P10992435911689519915.Spec := by
  sequence_tactic Tactics.keepers_merged [A048501] [A048501.P10992435911689519915.a, A048501.P10291390508317095551.a] []

end A048501

/-! ## A048501.P16753712503708794179

`∑[ogf((1-3x+10x^2)/(1-4x+4x^2))]`
-/

namespace A048501.P16753712503708794179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 10] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048501.P16753712503708794179

namespace A048501

/-- `∑[ogf((1-3x+10x^2)/(1-4x+4x^2))]` -/
def P16753712503708794179.Spec : Prop :=
  ∀ n, P16753712503708794179.a n = A048501 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16753712503708794179.correct : P16753712503708794179.Spec := by
  sequence_tactic Tactics.keepers_merged [A048501] [A048501.P16753712503708794179.f1, A048501.P16753712503708794179.a, A048501.P10291390508317095551.a] []

end A048501

/-! ## A048501.P194964194653306527

`4*(a(n-1)+2-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A048501.P194964194653306527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) + (2 - a (n - 2)))

end

end A048501.P194964194653306527

namespace A048501

/-- `4*(a(n-1)+2-a(n-2))` -/
def P194964194653306527.Spec : Prop :=
  ∀ n, P194964194653306527.a n = A048501 n

/-- Found by the tactic `keepers_merged`. -/
theorem P194964194653306527.correct : P194964194653306527.Spec := by
  sequence_tactic Tactics.keepers_merged [A048501] [A048501.P194964194653306527.a, A048501.P10291390508317095551.a] []

end A048501

/-! ## A048501.P10291390508317095551

`4*(2-(a(n-2)-a(n-1)))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048501

/-- `4*(2-(a(n-2)-a(n-1)))` -/
def P10291390508317095551.Spec : Prop :=
  ∀ n, P10291390508317095551.a n = A048501 n

theorem P10291390508317095551.correct : P10291390508317095551.Spec := by
  intro n
  simp only [A048501]

end A048501

/-! ## A048501.P13032854300879957574

`∑[a(n-1)+a(n-1)+2^(n+1)]` with `a(0)=1, a(1)=1`
-/

namespace A048501.P13032854300879957574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 2 ^ (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048501.P13032854300879957574

namespace A048501

/-- `∑[a(n-1)+a(n-1)+2^(n+1)]` -/
def P13032854300879957574.Spec : Prop :=
  ∀ n, (P13032854300879957574.a n : ℤ) = A048501 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13032854300879957574.correct : P13032854300879957574.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048501] [A048501.P13032854300879957574.f1, A048501.P13032854300879957574.a, A048501.P10291390508317095551.a] []

end A048501

/-! ## A048501.P8830060967817115734

`A118415(n)+a(n-1)` with `a(0)=1`
-/

namespace A048501.P8830060967817115734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A118415 n + a (n - 1)

end

end A048501.P8830060967817115734

namespace A048501

/-- `A118415(n)+a(n-1)` -/
def P8830060967817115734.Spec : Prop :=
  ∀ n, P8830060967817115734.a n = A048501 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8830060967817115734.correct : P8830060967817115734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048501] [A048501.P8830060967817115734.a, A048501.P10291390508317095551.a] [A118415, A118415.P7682616475618556844.a]

end A048501

/-! ## A048501.P14524524072323466083

`∑[(abs(2-4*n)-1)*A011782(n)]`
-/

namespace A048501.P14524524072323466083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|2 - (4 * n : ℤ)| - 1) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048501.P14524524072323466083

namespace A048501

/-- `∑[(abs(2-4*n)-1)*A011782(n)]` -/
def P14524524072323466083.Spec : Prop :=
  ∀ n, P14524524072323466083.a n = A048501 n

end A048501

/-!
# A048502: a(n) = 2^(n-1)*(9*n-16) + 9.

The programs for A048502, the canonical program `A048502.P2219356796365350861` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048502 has offset 0).

The definition of A048502 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048502.anchor (n : ℕ) : (A048502 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((9 * n : ℤ) - 16 : ℚ) + 9` in `Proof.A048.A048502`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048502.P6539503400390906129

`ogf((1-3x+11x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048502.P6539503400390906129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 11] [1, -5, 8, -4] n

end

end A048502.P6539503400390906129

namespace A048502

/-- `ogf((1-3x+11x^2)/(1-5x+8x^2-4x^3))` -/
def P6539503400390906129.Spec : Prop :=
  ∀ n, P6539503400390906129.a n = A048502 n

end A048502

/-! ## A048502.P2219356796365350861

`2^(n-1)*(9*n-16)+9`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048502

/-- `2^(n-1)*(9*n-16)+9` -/
def P2219356796365350861.Spec : Prop :=
  ∀ n, P2219356796365350861.a n = (A048502 n : ℚ)

end A048502

/-! ## A048502.P12607939635547951455

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=13`
-/

namespace A048502.P12607939635547951455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 13] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048502.P12607939635547951455

namespace A048502

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P12607939635547951455.Spec : Prop :=
  ∀ n, P12607939635547951455.a n = A048502 n

end A048502

/-! ## A048502.P10340421537132429960

`4*(a(n-1)+2-a(n-2))+1` with `a(0)=1, a(1)=2`
-/

namespace A048502.P10340421537132429960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) + 2 - a (n - 2)) + 1

end

end A048502.P10340421537132429960

namespace A048502

/-- `4*(a(n-1)+2-a(n-2))+1` -/
def P10340421537132429960.Spec : Prop :=
  ∀ n, P10340421537132429960.a n = A048502 n

end A048502

/-! ## A048502.P12795026021388475314

`∑[A011782(n)+9*A139756(n)]`
-/

namespace A048502.P12795026021388475314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + 9 * A139756 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048502.P12795026021388475314

namespace A048502

/-- `∑[A011782(n)+9*A139756(n)]` -/
def P12795026021388475314.Spec : Prop :=
  ∀ n, P12795026021388475314.a n = A048502 n

end A048502

/-! ## A048502.P2327732926351900578

`A048494(eq[8, A002262(n)])`
-/

namespace A048502.P2327732926351900578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048502.P2327732926351900578

namespace A048502

/-- `A048494(eq[8, A002262(n)])` -/
def P2327732926351900578.Spec : Prop :=
  ∀ n, P2327732926351900578.a n = A048502 n

end A048502

/-!
# A048503: Expansion of g.f. (1 - 4*x + 6*x^2 - 2*x^3)/((1-x)^3*(1-2*x)^2).

The programs for A048503, the canonical program `A048503.P2433676022527892211` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048503 has offset 0).

The definition of A048503 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x+6x^2-2x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))` (program `A048503.P2433676022527892211`, by `A048503.P2433676022527892211.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048503.P15002060044115626457

`(14+7*n+n²+(n-3)*2^(n+2))/2`
-/

namespace A048503.P15002060044115626457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((14 + 7 * n + n ^ 2 : ℤ) + ((n : ℤ) - 3) * (2 ^ (n + 2) : ℤ) : ℚ) / 2

end

end A048503.P15002060044115626457

namespace A048503

/-- `(14+7*n+n²+(n-3)*2^(n+2))/2` -/
def P15002060044115626457.Spec : Prop :=
  ∀ n, P15002060044115626457.a n = (A048503 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15002060044115626457.correct : P15002060044115626457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048503, Nat.add_sub_cancel, A048503.P15002060044115626457.a, A048503.P2433676022527892211.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A048503

/-! ## A048503.P2433676022527892211

`ogf((1-4x+6x^2-2x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048503

/-- `ogf((1-4x+6x^2-2x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))` -/
def P2433676022527892211.Spec : Prop :=
  ∀ n, P2433676022527892211.a n = A048503 n

theorem P2433676022527892211.correct : P2433676022527892211.Spec := by
  intro n
  simp only [A048503]

end A048503

/-! ## A048503.P16004084024822336567

`∑[∑[4*(1/4+a(n-1)-a(n-2))]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A048503.P16004084024822336567
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  4 * ((1 : ℚ) / 4 + (f2 (n - 1) - f2 (n - 2)))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P16004084024822336567

namespace A048503

/-- `∑[∑[4*(1/4+a(n-1)-a(n-2))]]` -/
def P16004084024822336567.Spec : Prop :=
  ∀ n, P16004084024822336567.a n = (A048503 n : ℚ)

end A048503

/-! ## A048503.P14155604695746347499

`∑[∑[4*(a(n-1)-(a(n-2)-1/4))]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A048503.P14155604695746347499
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  4 * (f2 (n - 1) - (f2 (n - 2) - (1 : ℚ) / 4))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P14155604695746347499

namespace A048503

/-- `∑[∑[4*(a(n-1)-(a(n-2)-1/4))]]` -/
def P14155604695746347499.Spec : Prop :=
  ∀ n, P14155604695746347499.a n = (A048503 n : ℚ)

end A048503

/-! ## A048503.P15805676916413587754

`∑[∑[or(1, A097064(n))]]`
-/

namespace A048503.P15805676916413587754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A097064 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P15805676916413587754

namespace A048503

/-- `∑[∑[or(1, A097064(n))]]` -/
def P15805676916413587754.Spec : Prop :=
  ∀ n, P15805676916413587754.a n = A048503 n

end A048503

/-! ## A048503.P17575052144862232870

`∑[∑[∑[A057711(n)]]+1]`
-/

namespace A048503.P17575052144862232870
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P17575052144862232870

namespace A048503

/-- `∑[∑[∑[A057711(n)]]+1]` -/
def P17575052144862232870.Spec : Prop :=
  ∀ n, P17575052144862232870.a n = A048503 n

end A048503

/-! ## A048503.P4060542025342614810

`∑[5+(n-2)*A000051(n)]`
-/

namespace A048503.P4060542025342614810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 + ((n : ℤ) - 2) * A000051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P4060542025342614810

namespace A048503

/-- `∑[5+(n-2)*A000051(n)]` -/
def P4060542025342614810.Spec : Prop :=
  ∀ n, P4060542025342614810.a n = A048503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4060542025342614810.correct : P4060542025342614810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048503] [A048503.P4060542025342614810.f1, A048503.P4060542025342614810.a, A048503.P2433676022527892211.a] [A000051, A000051.P14067217022188782580.a]

end A048503

/-! ## A048503.P17006302387719699022

`∑[ceil(∑[A000337(n)+1]/2)]`
-/

namespace A048503.P17006302387719699022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P17006302387719699022

namespace A048503

/-- `∑[ceil(∑[A000337(n)+1]/2)]` -/
def P17006302387719699022.Spec : Prop :=
  ∀ n, P17006302387719699022.a n = A048503 n

end A048503

/-! ## A048503.P879861899252613058

`A130104(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A048503.P879861899252613058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130104 n + 2 * a (n - 1)

end

end A048503.P879861899252613058

namespace A048503

/-- `A130104(n)+2*a(n-1)` -/
def P879861899252613058.Spec : Prop :=
  ∀ n, P879861899252613058.a n = A048503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P879861899252613058.correct : P879861899252613058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048503] [A048503.P879861899252613058.a, A048503.P2433676022527892211.a] [A130104, A130104.P8211149211931435039.a]

end A048503

/-! ## A048503.P7312100147508852700

`A360606(n)+A084634(n)`
-/

namespace A048503.P7312100147508852700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360606 n + A084634 n

end

end A048503.P7312100147508852700

namespace A048503

/-- `A360606(n)+A084634(n)` -/
def P7312100147508852700.Spec : Prop :=
  ∀ n, P7312100147508852700.a n = A048503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7312100147508852700.correct : P7312100147508852700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048503] [A048503.P7312100147508852700.a, A048503.P2433676022527892211.a] [A084634, A084634.P2714212107151663742.a, A360606, A360606.P14808680459708010105.a]

end A048503

/-! ## A048503.P11453242463521428739

`A048481(n)-∑[A000295(n)]`
-/

namespace A048503.P11453242463521428739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048481 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P11453242463521428739

namespace A048503

/-- `A048481(n)-∑[A000295(n)]` -/
def P11453242463521428739.Spec : Prop :=
  ∀ n, P11453242463521428739.a n = A048503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11453242463521428739.correct : P11453242463521428739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048503] [A048503.P11453242463521428739.f1, A048503.P11453242463521428739.a, A048503.P2433676022527892211.a] [A000295, A000295.P9955939544913215267.a, A048481, A048481.P7174928985242152464.a]

end A048503

/-! ## A048503.P14946282965242958154

`∑[A069229(n)]-A109363(n)`
-/

namespace A048503.P14946282965242958154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A109363 n

end

end A048503.P14946282965242958154

namespace A048503

/-- `∑[A069229(n)]-A109363(n)` -/
def P14946282965242958154.Spec : Prop :=
  ∀ n, P14946282965242958154.a n = A048503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14946282965242958154.correct : P14946282965242958154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048503] [A048503.P14946282965242958154.f1, A048503.P14946282965242958154.a, A048503.P2433676022527892211.a] [A069229, A069229.P9777305323734948243.a, A109363, A109363.P398444148463414969.a]

end A048503

/-! ## A048503.P9608591970990875671

`A104747(n+1)-A000295(n+1)`
-/

namespace A048503.P9608591970990875671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104747 (n + 1) - A000295 (n + 1)

end

end A048503.P9608591970990875671

namespace A048503

/-- `A104747(n+1)-A000295(n+1)` -/
def P9608591970990875671.Spec : Prop :=
  ∀ n, P9608591970990875671.a n = A048503 n

end A048503

/-! ## A048503.P3484005706870378556

`∑[A181527(n)+1]-A181527(n)`
-/

namespace A048503.P3484005706870378556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181527 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A181527 n

end

end A048503.P3484005706870378556

namespace A048503

/-- `∑[A181527(n)+1]-A181527(n)` -/
def P3484005706870378556.Spec : Prop :=
  ∀ n, P3484005706870378556.a n = A048503 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3484005706870378556.correct : P3484005706870378556.Spec := by
  sequence_tactic Tactics.window7_closers_references [A048503] [A048503.P3484005706870378556.f1, A048503.P3484005706870378556.a, A048503.P2433676022527892211.a] [A181527, A181527.P11662454656955392075.a]

end A048503

/-! ## A048503.P6208883596084480135

`A000124(n)+∑[A088578(n)]-A088578(n)`
-/

namespace A048503.P6208883596084480135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n + (∑ j ∈ Finset.range (n + 1), f1 j - A088578 n)

end

end A048503.P6208883596084480135

namespace A048503

/-- `A000124(n)+∑[A088578(n)]-A088578(n)` -/
def P6208883596084480135.Spec : Prop :=
  ∀ n, P6208883596084480135.a n = A048503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6208883596084480135.correct : P6208883596084480135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048503] [A048503.P6208883596084480135.f1, A048503.P6208883596084480135.a, A048503.P2433676022527892211.a] [A000124, A000124.P675563980313077261.a, A088578, A088578.P14643201218299381926.a]

end A048503

/-! ## A048503.P7071960455434712814

`∑[A088578(n)+A028310(n)]-A088578(n)`
-/

namespace A048503.P7071960455434712814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088578 n + A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A088578 n

end

end A048503.P7071960455434712814

namespace A048503

/-- `∑[A088578(n)+A028310(n)]-A088578(n)` -/
def P7071960455434712814.Spec : Prop :=
  ∀ n, P7071960455434712814.a n = A048503 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7071960455434712814.correct : P7071960455434712814.Spec := by
  sequence_tactic Tactics.window7_closers_references [A048503] [A048503.P7071960455434712814.f1, A048503.P7071960455434712814.a, A048503.P2433676022527892211.a] [A028310, A028310.P18130301328277559831.a, A088578, A088578.P14643201218299381926.a]

end A048503

/-! ## A048503.P4321770181364934736

`∑[∑[A007664(1+C(n, 2))]]`
-/

namespace A048503.P4321770181364934736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 (1 + Nat.choose n 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048503.P4321770181364934736

namespace A048503

/-- `∑[∑[A007664(1+C(n, 2))]]` -/
def P4321770181364934736.Spec : Prop :=
  ∀ n, P4321770181364934736.a n = A048503 n

end A048503

/-! ## A048503.P16422550052981788690

`A210217(A034856(n+1))+n`
-/

namespace A048503.P16422550052981788690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210217 (A034856 (n + 1)).toNat + (n : ℤ)

end

end A048503.P16422550052981788690

namespace A048503

/-- `A210217(A034856(n+1))+n` -/
def P16422550052981788690.Spec : Prop :=
  ∀ n, P16422550052981788690.a n = A048503 n

end A048503

/-!
# A048504: a(n) = T(n,n), array T given by A048494.

The programs for A048504, the canonical program `A048504.P8231006774109252804` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048504 has offset 0).

The definition of A048504 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048504.P8231006774109252804

`n*(n-1)*2^(n-1)+n+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048504

/-- `n*(n-1)*2^(n-1)+n+1` -/
def P8231006774109252804.Spec : Prop :=
  ∀ n, P8231006774109252804.a n = (A048504 n : ℚ)

end A048504

/-! ## A048504.P12841161324911858479

`ogf((1-6x+16x^2-16x^3+4x^4)/(1-8x+25x^2-38x^3+28x^4-8x^5))`
-/

namespace A048504.P12841161324911858479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 16, -16, 4] [1, -8, 25, -38, 28, -8] n

end

end A048504.P12841161324911858479

namespace A048504

/-- `ogf((1-6x+16x^2-16x^3+4x^4)/(1-8x+25x^2-38x^3+28x^4-8x^5))` -/
def P12841161324911858479.Spec : Prop :=
  ∀ n, P12841161324911858479.a n = A048504 n

end A048504

/-! ## A048504.P6663428726342698295

`2^n*C(n, 2)+1+n`
-/

namespace A048504.P6663428726342698295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.choose n 2 + (1 + n)

end

end A048504.P6663428726342698295

namespace A048504

/-- `2^n*C(n, 2)+1+n` -/
def P6663428726342698295.Spec : Prop :=
  ∀ n, (P6663428726342698295.a n : ℤ) = A048504 n

end A048504

/-! ## A048504.P2077015428464996434

`C(n, 2)*2^n-xor(n, -1)`
-/

namespace A048504.P2077015428464996434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 * 2 ^ n : ℤ) - Int.xor (n : ℤ) (-1)

end

end A048504.P2077015428464996434

namespace A048504

/-- `C(n, 2)*2^n-xor(n, -1)` -/
def P2077015428464996434.Spec : Prop :=
  ∀ n, P2077015428464996434.a n = A048504 n

end A048504

/-! ## A048504.P388208115254785253

`n+1+∑{#}[n-1, #*2^n]`
-/

namespace A048504.P388208115254785253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + ∑ k ∈ Finset.range (f1 n + 1).toNat, k * 2 ^ n

end

end A048504.P388208115254785253

namespace A048504

/-- `n+1+∑{#}[n-1, #*2^n]` -/
def P388208115254785253.Spec : Prop :=
  ∀ n, (P388208115254785253.a n : ℤ) = A048504 n

end A048504

/-! ## A048504.P9595958021437851008

`or(n+1, A100381(n))`
-/

namespace A048504.P9595958021437851008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A100381 n)

end

end A048504.P9595958021437851008

namespace A048504

/-- `or(n+1, A100381(n))` -/
def P9595958021437851008.Spec : Prop :=
  ∀ n, P9595958021437851008.a n = A048504 n

end A048504

/-! ## A048504.P418842095904183637

`or(2*A001815(n), n+1)`
-/

namespace A048504.P418842095904183637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * A001815 n) (n + 1 : ℤ)

end

end A048504.P418842095904183637

namespace A048504

/-- `or(2*A001815(n), n+1)` -/
def P418842095904183637.Spec : Prop :=
  ∀ n, P418842095904183637.a n = A048504 n

end A048504

/-! ## A048504.P4255261484177970402

`∑[(n-1)*A129953(n)+1]`
-/

namespace A048504.P4255261484177970402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A129953 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048504.P4255261484177970402

namespace A048504

/-- `∑[(n-1)*A129953(n)+1]` -/
def P4255261484177970402.Spec : Prop :=
  ∀ n, P4255261484177970402.a n = A048504 n

end A048504

/-! ## A048504.P611230838173920004

`∑[(n+2)*A139756(n)+1]`
-/

namespace A048504.P611230838173920004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A139756 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048504.P611230838173920004

namespace A048504

/-- `∑[(n+2)*A139756(n)+1]` -/
def P611230838173920004.Spec : Prop :=
  ∀ n, P611230838173920004.a n = A048504 n

end A048504

/-! ## A048504.P1347756851356337259

`or(n+1, (n-1)*A001787(n))`
-/

namespace A048504.P1347756851356337259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (((n : ℤ) - 1) * A001787 n)

end

end A048504.P1347756851356337259

namespace A048504

/-- `or(n+1, (n-1)*A001787(n))` -/
def P1347756851356337259.Spec : Prop :=
  ∀ n, P1347756851356337259.a n = A048504 n

end A048504

/-! ## A048504.P13974683527081996934

`or(n+1, C(n, 2)*A000079(n))`
-/

namespace A048504.P13974683527081996934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) ((Nat.choose n 2 : ℤ) * A000079 n)

end

end A048504.P13974683527081996934

namespace A048504

/-- `or(n+1, C(n, 2)*A000079(n))` -/
def P13974683527081996934.Spec : Prop :=
  ∀ n, P13974683527081996934.a n = A048504 n

end A048504

/-! ## A048504.P12415246922045754530

`∑[(∑[n]-1)*A131577(n)+1]`
-/

namespace A048504.P12415246922045754530
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1) * A131577 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048504.P12415246922045754530

namespace A048504

/-- `∑[(∑[n]-1)*A131577(n)+1]` -/
def P12415246922045754530.Spec : Prop :=
  ∀ n, P12415246922045754530.a n = A048504 n

end A048504

/-! ## A048504.P14320915983548165647

`or(n+1, A330592(A004277(n)))`
-/

namespace A048504.P14320915983548165647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A330592 (A004277 n).toNat)

end

end A048504.P14320915983548165647

namespace A048504

/-- `or(n+1, A330592(A004277(n)))` -/
def P14320915983548165647.Spec : Prop :=
  ∀ n, P14320915983548165647.a n = A048504 n

end A048504

/-! ## A048504.P5962328402629765491

`xor(A000027(n+1), A100381(n))`
-/

namespace A048504.P5962328402629765491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000027 (n + 1)) (A100381 n)

end

end A048504.P5962328402629765491

namespace A048504

/-- `xor(A000027(n+1), A100381(n))` -/
def P5962328402629765491.Spec : Prop :=
  ∀ n, P5962328402629765491.a n = A048504 n

end A048504

/-! ## A048504.P11580154551515355428

`xor(A069782(n+1), A100381(n))`
-/

namespace A048504.P11580154551515355428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A069782 (n + 1)) (A100381 n)

end

end A048504.P11580154551515355428

namespace A048504

/-- `xor(A069782(n+1), A100381(n))` -/
def P11580154551515355428.Spec : Prop :=
  ∀ n, P11580154551515355428.a n = A048504 n

end A048504

/-! ## A048504.P6987917726099657420

`∑{#}[n, #*(n-1)*C(n, #)+1]`
-/

namespace A048504.P6987917726099657420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k : ℤ) * ((n : ℤ) - 1) * (Nat.choose n k : ℤ) + 1)

end

end A048504.P6987917726099657420

namespace A048504

/-- `∑{#}[n, #*(n-1)*C(n, #)+1]` -/
def P6987917726099657420.Spec : Prop :=
  ∀ n, P6987917726099657420.a n = A048504 n

end A048504

/-! ## A048504.P18022310696069057242

`(A128798(n)+A036289(n+1))/A000079(n+1)`
-/

namespace A048504.P18022310696069057242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128798 n + A036289 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A048504.P18022310696069057242

namespace A048504

/-- `(A128798(n)+A036289(n+1))/A000079(n+1)` -/
def P18022310696069057242.Spec : Prop :=
  ∀ n, P18022310696069057242.a n = (A048504 n : ℚ)

end A048504

/-!
# A048506: a(n) = T(0,n), array T given by A048505.

The programs for A048506, the canonical program `A048506.P13573273877290027118` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048506 has offset 0).

The definition of A048506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048506.P2500265143826289307

`n*(n+1)*2^(n-2)+1`
-/

namespace A048506.P2500265143826289307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + 1

end

end A048506.P2500265143826289307

namespace A048506

/-- `n*(n+1)*2^(n-2)+1` -/
def P2500265143826289307.Spec : Prop :=
  ∀ n, P2500265143826289307.a n = (A048506 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2500265143826289307.correct : P2500265143826289307.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048506, Nat.add_sub_cancel, A048506.P2500265143826289307.a, A048506.P13573273877290027118.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048506, Nat.add_sub_cancel, A048506.P2500265143826289307.a, A048506.P13573273877290027118.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048506

/-! ## A048506.P9895384750730756843

`ogf((1-5x+11x^2-8x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048506.P9895384750730756843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 11, -8] [1, -7, 18, -20, 8] n

end

end A048506.P9895384750730756843

namespace A048506

/-- `ogf((1-5x+11x^2-8x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P9895384750730756843.Spec : Prop :=
  ∀ n, P9895384750730756843.a n = A048506 n

/-- Found by the tactic `generating_function`. -/
theorem P9895384750730756843.correct : P9895384750730756843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048506, Nat.add_sub_cancel, A048506.P9895384750730756843.a, A048506.P13573273877290027118.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048506

/-! ## A048506.P13573273877290027118

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=25`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048506

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P13573273877290027118.Spec : Prop :=
  ∀ n, P13573273877290027118.a n = A048506 n

theorem P13573273877290027118.correct : P13573273877290027118.Spec := by
  intro n
  simp only [A048506]

end A048506

/-! ## A048506.P14983711563303791753

`∑{#}[n, #*2^(n-1)]+1`
-/

namespace A048506.P14983711563303791753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A048506.P14983711563303791753

namespace A048506

/-- `∑{#}[n, #*2^(n-1)]+1` -/
def P14983711563303791753.Spec : Prop :=
  ∀ n, P14983711563303791753.a n = (A048506 n : ℚ)

end A048506

/-! ## A048506.P10703382107408931772

`1+C(n+1, 2)*2^(n-1)`
-/

namespace A048506.P10703382107408931772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (Nat.choose (n + 1) 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A048506.P10703382107408931772

namespace A048506

/-- `1+C(n+1, 2)*2^(n-1)` -/
def P10703382107408931772.Spec : Prop :=
  ∀ n, P10703382107408931772.a n = (A048506 n : ℚ)

end A048506

/-! ## A048506.P10118464721633632289

`C(n+1, 2)/2*2^n+1`
-/

namespace A048506.P10118464721633632289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℚ) / 2 * (2 ^ n : ℚ) + 1

end

end A048506.P10118464721633632289

namespace A048506

/-- `C(n+1, 2)/2*2^n+1` -/
def P10118464721633632289.Spec : Prop :=
  ∀ n, P10118464721633632289.a n = (A048506 n : ℚ)

end A048506

/-! ## A048506.P10487753348012032911

`A001793(n)+a(n-1)` with `a(0)=1`
-/

namespace A048506.P10487753348012032911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001793 n + a (n - 1)

end

end A048506.P10487753348012032911

namespace A048506

/-- `A001793(n)+a(n-1)` -/
def P10487753348012032911.Spec : Prop :=
  ∀ n, P10487753348012032911.a n = A048506 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10487753348012032911.correct : P10487753348012032911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048506] [A048506.P10487753348012032911.a, A048506.P13573273877290027118.a] [A001793, A001793.P3369788768665076817.a]

end A048506

/-! ## A048506.P16885551585927008146

`∏{e}[A020639(11*n+19), n*A049610(n+1)+#]`
-/

namespace A048506.P16885551585927008146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (11 * n + 19)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((n : ℤ) * A049610 (n + 1) + (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A048506.P16885551585927008146

namespace A048506

/-- `∏{e}[A020639(11*n+19), n*A049610(n+1)+#]` -/
def P16885551585927008146.Spec : Prop :=
  ∀ n, P16885551585927008146.a n = A048506 n

end A048506

/-! ## A048506.P7026183746187013716

`ceil(A048482(n)/2)`
-/

namespace A048506.P7026183746187013716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048482 n : ℚ) / 2⌉

end

end A048506.P7026183746187013716

namespace A048506

/-- `ceil(A048482(n)/2)` -/
def P7026183746187013716.Spec : Prop :=
  ∀ n, P7026183746187013716.a n = A048506 n

end A048506

/-! ## A048506.P14571708087110861860

`(∑[n]*A000079(n)+2)/2`
-/

namespace A048506.P14571708087110861860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000079 n + 2 : ℚ) / 2

end

end A048506.P14571708087110861860

namespace A048506

/-- `(∑[n]*A000079(n)+2)/2` -/
def P14571708087110861860.Spec : Prop :=
  ∀ n, P14571708087110861860.a n = (A048506 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14571708087110861860.correct : P14571708087110861860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048506] [A048506.P14571708087110861860.f1, A048506.P14571708087110861860.a, A048506.P13573273877290027118.a] [A000079, A000079.P10855139691139572931.a]

end A048506

/-! ## A048506.P4473010939074690165

`(A003013(n+1)-(n-1))/2`
-/

namespace A048506.P4473010939074690165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003013 (n + 1) - ((n : ℤ) - 1) : ℚ) / 2

end

end A048506.P4473010939074690165

namespace A048506

/-- `(A003013(n+1)-(n-1))/2` -/
def P4473010939074690165.Spec : Prop :=
  ∀ n, P4473010939074690165.a n = (A048506 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4473010939074690165.correct : P4473010939074690165.Spec := by
  sequence_tactic Tactics.window7_closers_references [A048506] [A048506.P4473010939074690165.a, A048506.P13573273877290027118.a] [A003013, A003013.P16339675636839990099.a, A002999, A002999.P10456971265998579348.a]

end A048506

/-! ## A048506.P1656935430814407372

`((n+1)*A001787(n)+2)/2`
-/

namespace A048506.P1656935430814407372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A001787 n + 2 : ℚ) / 2

end

end A048506.P1656935430814407372

namespace A048506

/-- `((n+1)*A001787(n)+2)/2` -/
def P1656935430814407372.Spec : Prop :=
  ∀ n, P1656935430814407372.a n = (A048506 n : ℚ)

end A048506

/-! ## A048506.P3111472798765478279

`(2^n*A000217(n)+2)/2`
-/

namespace A048506.P3111472798765478279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) * A000217 n + 2 : ℚ) / 2

end

end A048506.P3111472798765478279

namespace A048506

/-- `(2^n*A000217(n)+2)/2` -/
def P3111472798765478279.Spec : Prop :=
  ∀ n, P3111472798765478279.a n = (A048506 n : ℚ)

end A048506

/-! ## A048506.P4804382988486102988

`(A002999(n+1)+A001489(2*n))/2`
-/

namespace A048506.P4804382988486102988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002999 (n + 1) + A001489 (2 * n) : ℚ) / 2

end

end A048506.P4804382988486102988

namespace A048506

/-- `(A002999(n+1)+A001489(2*n))/2` -/
def P4804382988486102988.Spec : Prop :=
  ∀ n, P4804382988486102988.a n = (A048506 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4804382988486102988.correct : P4804382988486102988.Spec := by
  sequence_tactic Tactics.window7_closers_references [A048506] [A048506.P4804382988486102988.a, A048506.P13573273877290027118.a] [A001489, A001489.P15233530513763566776.a, A002999, A002999.P10456971265998579348.a]

end A048506

/-! ## A048506.P5081559258517559947

`(2^(n-1)*A046092(n)+4)/4`
-/

namespace A048506.P5081559258517559947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A046092 n : ℚ) + 4) / 4

end

end A048506.P5081559258517559947

namespace A048506

/-- `(2^(n-1)*A046092(n)+4)/4` -/
def P5081559258517559947.Spec : Prop :=
  ∀ n, P5081559258517559947.a n = (A048506 n : ℚ)

end A048506

/-! ## A048506.P14425556323704176597

`∑{#}[n, C(n, #)*A253909(#)]`
-/

namespace A048506.P14425556323704176597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A253909 k

end

end A048506.P14425556323704176597

namespace A048506

/-- `∑{#}[n, C(n, #)*A253909(#)]` -/
def P14425556323704176597.Spec : Prop :=
  ∀ n, P14425556323704176597.a n = A048506 n

end A048506

/-! ## A048506.P16106021565141980501

`∑[A336996(n²+2)]`
-/

namespace A048506.P16106021565141980501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336996 (n ^ 2 + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048506.P16106021565141980501

namespace A048506

/-- `∑[A336996(n²+2)]` -/
def P16106021565141980501.Spec : Prop :=
  ∀ n, P16106021565141980501.a n = A048506 n

end A048506

/-! ## A048506.P41827056616339956

`A048505(∑[n])`
-/

namespace A048506.P41827056616339956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048506.P41827056616339956

namespace A048506

/-- `A048505(∑[n])` -/
def P41827056616339956.Spec : Prop :=
  ∀ n, P41827056616339956.a n = A048506 n

end A048506

/-! ## A048506.P5111835230077359332

`record[A048505(n)]`
-/

namespace A048506.P5111835230077359332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048506.P5111835230077359332

namespace A048506

/-- `record[A048505(n)]` -/
def P5111835230077359332.Spec : Prop :=
  ∀ n, P5111835230077359332.a n = A048506 n

end A048506

/-! ## A048506.P3298613042720383708

`record[n*A152568(n)+1]`
-/

namespace A048506.P3298613042720383708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A152568 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048506.P3298613042720383708

namespace A048506

/-- `record[n*A152568(n)+1]` -/
def P3298613042720383708.Spec : Prop :=
  ∀ n, P3298613042720383708.a n = A048506 n

end A048506

/-!
# A048507: a(n) = T(2,n), array T given by A048505.

The programs for A048507, the canonical program `A048507.P15286338838622512772` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048507 has offset 0).

The definition of A048507 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048507.P3457194782195800232

`(n²+9*n+16)*2^(n-2)-3`
-/

namespace A048507.P3457194782195800232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 9 * n + 16 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 3

end

end A048507.P3457194782195800232

namespace A048507

/-- `(n²+9*n+16)*2^(n-2)-3` -/
def P3457194782195800232.Spec : Prop :=
  ∀ n, P3457194782195800232.a n = (A048507 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P3457194782195800232.correct : P3457194782195800232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048507, Nat.add_sub_cancel, A048507.P3457194782195800232.a, A048507.P15286338838622512772.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048507, Nat.add_sub_cancel, A048507.P3457194782195800232.a, A048507.P15286338838622512772.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048507

/-! ## A048507.P6173116025551418186

`ogf((1+3x-17x^2+16x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048507.P6173116025551418186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -17, 16] [1, -7, 18, -20, 8] n

end

end A048507.P6173116025551418186

namespace A048507

/-- `ogf((1+3x-17x^2+16x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P6173116025551418186.Spec : Prop :=
  ∀ n, P6173116025551418186.a n = A048507 n

/-- Found by the tactic `generating_function`. -/
theorem P6173116025551418186.correct : P6173116025551418186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048507, Nat.add_sub_cancel, A048507.P6173116025551418186.a, A048507.P15286338838622512772.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048507

/-! ## A048507.P15286338838622512772

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=10, a(2)=35, a(3)=101`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048507

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P15286338838622512772.Spec : Prop :=
  ∀ n, P15286338838622512772.a n = A048507 n

theorem P15286338838622512772.correct : P15286338838622512772.Spec := by
  intro n
  simp only [A048507]

end A048507

/-! ## A048507.P10729704796508702102

`abs(3-A049611(2+n))`
-/

namespace A048507.P10729704796508702102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A049611 (2 + n)|

end

end A048507.P10729704796508702102

namespace A048507

/-- `abs(3-A049611(2+n))` -/
def P10729704796508702102.Spec : Prop :=
  ∀ n, P10729704796508702102.a n = A048507 n

end A048507

/-! ## A048507.P12132609149223760752

`record[abs(2-A049611(n))-1]`
-/

namespace A048507.P12132609149223760752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A049611 n| - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048507.P12132609149223760752

namespace A048507

/-- `record[abs(2-A049611(n))-1]` -/
def P12132609149223760752.Spec : Prop :=
  ∀ n, P12132609149223760752.a n = A048507 n

end A048507

/-! ## A048507.P10001569379531716821

`record[A084851(A008611(n))-3]`
-/

namespace A048507.P10001569379531716821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084851 (A008611 n).toNat - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048507.P10001569379531716821

namespace A048507

/-- `record[A084851(A008611(n))-3]` -/
def P10001569379531716821.Spec : Prop :=
  ∀ n, P10001569379531716821.a n = A048507 n

end A048507

/-! ## A048507.P8676425575945487539

`∑[A058396(n+1)-A000038(n)]`
-/

namespace A048507.P8676425575945487539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058396 (n + 1) - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048507.P8676425575945487539

namespace A048507

/-- `∑[A058396(n+1)-A000038(n)]` -/
def P8676425575945487539.Spec : Prop :=
  ∀ n, P8676425575945487539.a n = A048507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8676425575945487539.correct : P8676425575945487539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048507] [A048507.P8676425575945487539.f1, A048507.P8676425575945487539.a, A048507.P15286338838622512772.a] [A000038, A000038.P13734959004655594922.a, A058396, A058396.P10499411941867456114.a, A000007, A000007.P6599383543502402472.a]

end A048507

/-! ## A048507.P12544351288163498483

`Δ[A001793(n+1)-3*n]`
-/

namespace A048507.P12544351288163498483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001793 (n + 1) - (3 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048507.P12544351288163498483

namespace A048507

/-- `Δ[A001793(n+1)-3*n]` -/
def P12544351288163498483.Spec : Prop :=
  ∀ n, P12544351288163498483.a n = A048507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12544351288163498483.correct : P12544351288163498483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048507] [A048507.P12544351288163498483.f1, A048507.P12544351288163498483.a, A048507.P15286338838622512772.a] [A001793, A001793.P3369788768665076817.a]

end A048507

/-! ## A048507.P4064831474512724074

`Δ[Δ[A048506(n)]-3*n]`
-/

namespace A048507.P4064831474512724074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048506 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (3 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048507.P4064831474512724074

namespace A048507

/-- `Δ[Δ[A048506(n)]-3*n]` -/
def P4064831474512724074.Spec : Prop :=
  ∀ n, P4064831474512724074.a n = A048507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4064831474512724074.correct : P4064831474512724074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048507] [A048507.P4064831474512724074.f2, A048507.P4064831474512724074.f1, A048507.P4064831474512724074.a, A048507.P15286338838622512772.a] [A048506, A048506.P13573273877290027118.a]

end A048507

/-! ## A048507.P14162318111599002944

`Δ[Δ[A001788(n)]-(3*n+1)]`
-/

namespace A048507.P14162318111599002944
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (3 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048507.P14162318111599002944

namespace A048507

/-- `Δ[Δ[A001788(n)]-(3*n+1)]` -/
def P14162318111599002944.Spec : Prop :=
  ∀ n, P14162318111599002944.a n = A048507 n

end A048507

/-! ## A048507.P11690650718053216472

`∑{#}[n+1, C(n+1, #)*A135405(#)]`
-/

namespace A048507.P11690650718053216472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A135405 k

end

end A048507.P11690650718053216472

namespace A048507

/-- `∑{#}[n+1, C(n+1, #)*A135405(#)]` -/
def P11690650718053216472.Spec : Prop :=
  ∀ n, P11690650718053216472.a n = A048507 n

end A048507

/-! ## A048507.P1914775666003925797

`record[A055252(n+1)-3]`
-/

namespace A048507.P1914775666003925797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055252 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048507.P1914775666003925797

namespace A048507

/-- `record[A055252(n+1)-3]` -/
def P1914775666003925797.Spec : Prop :=
  ∀ n, P1914775666003925797.a n = A048507 n

end A048507

/-! ## A048507.P2965793044605945575

`A048505(∑[n+2]+3)`
-/

namespace A048507.P2965793044605945575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A048507.P2965793044605945575

namespace A048507

/-- `A048505(∑[n+2]+3)` -/
def P2965793044605945575.Spec : Prop :=
  ∀ n, P2965793044605945575.a n = A048507 n

end A048507

/-!
# A048508: a(n) = T(3,n), array T given by A048505.

The programs for A048508, the canonical program `A048508.P136150492347031397` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048508 has offset 0).

The definition of A048508 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048508.P999404958235077501

`(n+4)*(n+9)*2^(n-2)-8`
-/

namespace A048508.P999404958235077501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 4) * (n + 9) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 8

end

end A048508.P999404958235077501

namespace A048508

/-- `(n+4)*(n+9)*2^(n-2)-8` -/
def P999404958235077501.Spec : Prop :=
  ∀ n, P999404958235077501.a n = (A048508 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P999404958235077501.correct : P999404958235077501.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048508, Nat.add_sub_cancel, A048508.P999404958235077501.a, A048508.P136150492347031397.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048508, Nat.add_sub_cancel, A048508.P999404958235077501.a, A048508.P136150492347031397.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048508

/-! ## A048508.P16826807368118234628

`ogf((1+10x-43x^2+40x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048508.P16826807368118234628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, -43, 40] [1, -7, 18, -20, 8] n

end

end A048508.P16826807368118234628

namespace A048508

/-- `ogf((1+10x-43x^2+40x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P16826807368118234628.Spec : Prop :=
  ∀ n, P16826807368118234628.a n = A048508 n

/-- Found by the tactic `generating_function`. -/
theorem P16826807368118234628.correct : P16826807368118234628.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048508, Nat.add_sub_cancel, A048508.P16826807368118234628.a, A048508.P136150492347031397.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048508

/-! ## A048508.P136150492347031397

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=17, a(2)=58, a(3)=160`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048508

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P136150492347031397.Spec : Prop :=
  ∀ n, P136150492347031397.a n = A048508 n

theorem P136150492347031397.correct : P136150492347031397.Spec := by
  intro n
  simp only [A048508]

end A048508

/-! ## A048508.P9258831427001129773

`Δ[A048507(n)-(8*n+7)]`
-/

namespace A048508.P9258831427001129773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048507 n - (8 * n + 7 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048508.P9258831427001129773

namespace A048508

/-- `Δ[A048507(n)-(8*n+7)]` -/
def P9258831427001129773.Spec : Prop :=
  ∀ n, P9258831427001129773.a n = A048508 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9258831427001129773.correct : P9258831427001129773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048508] [A048508.P9258831427001129773.f1, A048508.P9258831427001129773.a, A048508.P136150492347031397.a] [A048507, A048507.P15286338838622512772.a]

end A048508

/-! ## A048508.P11097205318742474145

`Δ[A084851(n+1)-A017077(n)]`
-/

namespace A048508.P11097205318742474145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084851 (n + 1) - A017077 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048508.P11097205318742474145

namespace A048508

/-- `Δ[A084851(n+1)-A017077(n)]` -/
def P11097205318742474145.Spec : Prop :=
  ∀ n, P11097205318742474145.a n = A048508 n

end A048508

/-! ## A048508.P8823115387470299551

`Δ[A049611(n+2)-A017101(n+1)]`
-/

namespace A048508.P8823115387470299551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049611 (n + 2) - A017101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048508.P8823115387470299551

namespace A048508

/-- `Δ[A049611(n+2)-A017101(n+1)]` -/
def P8823115387470299551.Spec : Prop :=
  ∀ n, P8823115387470299551.a n = A048508 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8823115387470299551.correct : P8823115387470299551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048508] [A048508.P8823115387470299551.f1, A048508.P8823115387470299551.a, A048508.P136150492347031397.a] [A017101, A017101.P13562222580894225451.a, A049611, A049611.P9845609520617594600.a]

end A048508

/-! ## A048508.P4733422054406655450

`A048505(A167614(n+2))`
-/

namespace A048508.P4733422054406655450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (A167614 (n + 2)).toNat

end

end A048508.P4733422054406655450

namespace A048508

/-- `A048505(A167614(n+2))` -/
def P4733422054406655450.Spec : Prop :=
  ∀ n, P4733422054406655450.a n = A048508 n

end A048508

/-!
# A048509: a(n) = T(4,n), array T given by A048505.

The programs for A048509, the canonical program `A048509.P7643559889150849208` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048509 has offset 0).

The definition of A048509 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048509.P14616637768825833167

`(n²+17*n+64)*2^(n-2)-15`
-/

namespace A048509.P14616637768825833167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 17 * n + 64 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 15

end

end A048509.P14616637768825833167

namespace A048509

/-- `(n²+17*n+64)*2^(n-2)-15` -/
def P14616637768825833167.Spec : Prop :=
  ∀ n, P14616637768825833167.a n = (A048509 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P14616637768825833167.correct : P14616637768825833167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048509, Nat.add_sub_cancel, A048509.P14616637768825833167.a, A048509.P7643559889150849208.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048509, Nat.add_sub_cancel, A048509.P14616637768825833167.a, A048509.P7643559889150849208.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048509

/-! ## A048509.P15806782194125468416

`ogf((1+19x-77x^2+72x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048509.P15806782194125468416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 19, -77, 72] [1, -7, 18, -20, 8] n

end

end A048509.P15806782194125468416

namespace A048509

/-- `ogf((1+19x-77x^2+72x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P15806782194125468416.Spec : Prop :=
  ∀ n, P15806782194125468416.a n = A048509 n

/-- Found by the tactic `generating_function`. -/
theorem P15806782194125468416.correct : P15806782194125468416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048509, Nat.add_sub_cancel, A048509.P15806782194125468416.a, A048509.P7643559889150849208.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048509

/-! ## A048509.P7643559889150849208

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=26, a(2)=87, a(3)=233`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048509

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P7643559889150849208.Spec : Prop :=
  ∀ n, P7643559889150849208.a n = A048509 n

theorem P7643559889150849208.correct : P7643559889150849208.Spec := by
  intro n
  simp only [A048509]

end A048509

/-! ## A048509.P16365405416608807651

`Δ[A048508(n)-A257645(n)]`
-/

namespace A048509.P16365405416608807651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048508 n - A257645 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048509.P16365405416608807651

namespace A048509

/-- `Δ[A048508(n)-A257645(n)]` -/
def P16365405416608807651.Spec : Prop :=
  ∀ n, P16365405416608807651.a n = A048509 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16365405416608807651.correct : P16365405416608807651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048509] [A048509.P16365405416608807651.f1, A048509.P16365405416608807651.a, A048509.P7643559889150849208.a] [A048508, A048508.P136150492347031397.a, A257645, A257645.P14432218990266036054.a]

end A048509

/-! ## A048509.P18277437551117804833

`A048505(eq[4, A002262(n)])`
-/

namespace A048509.P18277437551117804833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048509.P18277437551117804833

namespace A048509

/-- `A048505(eq[4, A002262(n)])` -/
def P18277437551117804833.Spec : Prop :=
  ∀ n, P18277437551117804833.a n = A048509 n

end A048509

/-!
# A048510: a(n) = T(5,n), array T given by A048505.

The programs for A048510, the canonical program `A048510.P3200567682381852816` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048510 has offset 0).

The definition of A048510 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048510.P15399364423971016772

`(n²+21*n+100)*2^(n-2)-24`
-/

namespace A048510.P15399364423971016772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 21 * n + 100 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 24

end

end A048510.P15399364423971016772

namespace A048510

/-- `(n²+21*n+100)*2^(n-2)-24` -/
def P15399364423971016772.Spec : Prop :=
  ∀ n, P15399364423971016772.a n = (A048510 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15399364423971016772.correct : P15399364423971016772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048510, Nat.add_sub_cancel, A048510.P15399364423971016772.a, A048510.P3200567682381852816.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048510, Nat.add_sub_cancel, A048510.P15399364423971016772.a, A048510.P3200567682381852816.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048510

/-! ## A048510.P553810369345422856

`ogf((1+30x-119x^2+112x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048510.P553810369345422856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 30, -119, 112] [1, -7, 18, -20, 8] n

end

end A048510.P553810369345422856

namespace A048510

/-- `ogf((1+30x-119x^2+112x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P553810369345422856.Spec : Prop :=
  ∀ n, P553810369345422856.a n = A048510 n

/-- Found by the tactic `generating_function`. -/
theorem P553810369345422856.correct : P553810369345422856.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048510, Nat.add_sub_cancel, A048510.P553810369345422856.a, A048510.P3200567682381852816.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048510

/-! ## A048510.P3200567682381852816

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=37, a(2)=122, a(3)=320`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048510

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P3200567682381852816.Spec : Prop :=
  ∀ n, P3200567682381852816.a n = A048510 n

theorem P3200567682381852816.correct : P3200567682381852816.Spec := by
  intro n
  simp only [A048510]

end A048510

/-! ## A048510.P16795975150689082185

`A048505(A167499(n+4))`
-/

namespace A048510.P16795975150689082185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (A167499 (n + 4)).toNat

end

end A048510.P16795975150689082185

namespace A048510

/-- `A048505(A167499(n+4))` -/
def P16795975150689082185.Spec : Prop :=
  ∀ n, P16795975150689082185.a n = A048510 n

end A048510

/-!
# A048511: a(n) = T(6,n), array T given by A048505.

The programs for A048511, the canonical program `A048511.P13463990798008911107` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048511 has offset 0).

The definition of A048511 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048511.P829932951773873775

`(n+9)*(n+16)*2^(n-2)-35`
-/

namespace A048511.P829932951773873775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 9) * (n + 16) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 35

end

end A048511.P829932951773873775

namespace A048511

/-- `(n+9)*(n+16)*2^(n-2)-35` -/
def P829932951773873775.Spec : Prop :=
  ∀ n, P829932951773873775.a n = (A048511 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P829932951773873775.correct : P829932951773873775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048511, Nat.add_sub_cancel, A048511.P829932951773873775.a, A048511.P13463990798008911107.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048511, Nat.add_sub_cancel, A048511.P829932951773873775.a, A048511.P13463990798008911107.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048511

/-! ## A048511.P10663873887108644762

`ogf((1+43x-169x^2+160x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048511.P10663873887108644762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 43, -169, 160] [1, -7, 18, -20, 8] n

end

end A048511.P10663873887108644762

namespace A048511

/-- `ogf((1+43x-169x^2+160x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P10663873887108644762.Spec : Prop :=
  ∀ n, P10663873887108644762.a n = A048511 n

/-- Found by the tactic `generating_function`. -/
theorem P10663873887108644762.correct : P10663873887108644762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048511, Nat.add_sub_cancel, A048511.P10663873887108644762.a, A048511.P13463990798008911107.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048511

/-! ## A048511.P13463990798008911107

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=50, a(2)=163, a(3)=421`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048511

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P13463990798008911107.Spec : Prop :=
  ∀ n, P13463990798008911107.a n = A048511 n

theorem P13463990798008911107.correct : P13463990798008911107.Spec := by
  intro n
  simp only [A048511]

end A048511

/-! ## A048511.P16812909196941801851

`Δ[A048510(n)-35*n]`
-/

namespace A048511.P16812909196941801851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048510 n - (35 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048511.P16812909196941801851

namespace A048511

/-- `Δ[A048510(n)-35*n]` -/
def P16812909196941801851.Spec : Prop :=
  ∀ n, P16812909196941801851.a n = A048511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16812909196941801851.correct : P16812909196941801851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048511] [A048511.P16812909196941801851.f1, A048511.P16812909196941801851.a, A048511.P13463990798008911107.a] [A048510, A048510.P3200567682381852816.a]

end A048511

/-! ## A048511.P12539899580274713840

`Δ[Δ[A048509(n)]-35*n]`
-/

namespace A048511.P12539899580274713840
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048509 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (35 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048511.P12539899580274713840

namespace A048511

/-- `Δ[Δ[A048509(n)]-35*n]` -/
def P12539899580274713840.Spec : Prop :=
  ∀ n, P12539899580274713840.a n = A048511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12539899580274713840.correct : P12539899580274713840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048511] [A048511.P12539899580274713840.f2, A048511.P12539899580274713840.f1, A048511.P12539899580274713840.a, A048511.P13463990798008911107.a] [A048509, A048509.P7643559889150849208.a]

end A048511

/-! ## A048511.P6967931342478701660

`A048505(A000096(n+5)+7)`
-/

namespace A048511.P6967931342478701660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (A000096 (n + 5) + 7).toNat

end

end A048511.P6967931342478701660

namespace A048511

/-- `A048505(A000096(n+5)+7)` -/
def P6967931342478701660.Spec : Prop :=
  ∀ n, P6967931342478701660.a n = A048511 n

end A048511

/-!
# A048512: a(n) = T(7,n), array T given by A048505.

The programs for A048512, the canonical program `A048512.P1969084138704957805` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048512 has offset 0).

The definition of A048512 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048512.P10277746947776527850

`(n²+29*n+196)*2^(n-2)-48`
-/

namespace A048512.P10277746947776527850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 29 * n + 196 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 48

end

end A048512.P10277746947776527850

namespace A048512

/-- `(n²+29*n+196)*2^(n-2)-48` -/
def P10277746947776527850.Spec : Prop :=
  ∀ n, P10277746947776527850.a n = (A048512 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10277746947776527850.correct : P10277746947776527850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048512, Nat.add_sub_cancel, A048512.P10277746947776527850.a, A048512.P1969084138704957805.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048512, Nat.add_sub_cancel, A048512.P10277746947776527850.a, A048512.P1969084138704957805.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048512

/-! ## A048512.P18263951559066416523

`ogf((1+58x-227x^2+216x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048512.P18263951559066416523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 58, -227, 216] [1, -7, 18, -20, 8] n

end

end A048512.P18263951559066416523

namespace A048512

/-- `ogf((1+58x-227x^2+216x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P18263951559066416523.Spec : Prop :=
  ∀ n, P18263951559066416523.a n = A048512 n

/-- Found by the tactic `generating_function`. -/
theorem P18263951559066416523.correct : P18263951559066416523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048512, Nat.add_sub_cancel, A048512.P18263951559066416523.a, A048512.P1969084138704957805.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048512

/-! ## A048512.P1969084138704957805

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=65, a(2)=210, a(3)=536`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048512

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P1969084138704957805.Spec : Prop :=
  ∀ n, P1969084138704957805.a n = A048512 n

theorem P1969084138704957805.correct : P1969084138704957805.Spec := by
  intro n
  simp only [A048512]

end A048512

/-! ## A048512.P11982057218326495485

`A048505(eq[7, col(n)])`
-/

namespace A048512.P11982057218326495485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A048512.P11982057218326495485

namespace A048512

/-- `A048505(eq[7, col(n)])` -/
def P11982057218326495485.Spec : Prop :=
  ∀ n, P11982057218326495485.a n = A048512 n

end A048512

/-!
# A048513: a(n) = T(8,n), array T given by A048505.

The programs for A048513, the canonical program `A048513.P290730893557178469` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048513 has offset 0).

The definition of A048513 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048513.P7819311905271726713

`(n²+33*n+256)*2^(n-2)-63`
-/

namespace A048513.P7819311905271726713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 33 * n + 256 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 63

end

end A048513.P7819311905271726713

namespace A048513

/-- `(n²+33*n+256)*2^(n-2)-63` -/
def P7819311905271726713.Spec : Prop :=
  ∀ n, P7819311905271726713.a n = (A048513 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7819311905271726713.correct : P7819311905271726713.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048513, Nat.add_sub_cancel, A048513.P7819311905271726713.a, A048513.P290730893557178469.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048513, Nat.add_sub_cancel, A048513.P7819311905271726713.a, A048513.P290730893557178469.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048513

/-! ## A048513.P16605070961938437071

`ogf((1+75x-293x^2+280x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048513.P16605070961938437071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 75, -293, 280] [1, -7, 18, -20, 8] n

end

end A048513.P16605070961938437071

namespace A048513

/-- `ogf((1+75x-293x^2+280x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P16605070961938437071.Spec : Prop :=
  ∀ n, P16605070961938437071.a n = A048513 n

/-- Found by the tactic `generating_function`. -/
theorem P16605070961938437071.correct : P16605070961938437071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048513, Nat.add_sub_cancel, A048513.P16605070961938437071.a, A048513.P290730893557178469.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048513

/-! ## A048513.P290730893557178469

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=82, a(2)=263, a(3)=665`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048513

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P290730893557178469.Spec : Prop :=
  ∀ n, P290730893557178469.a n = A048513 n

theorem P290730893557178469.correct : P290730893557178469.Spec := by
  intro n
  simp only [A048513]

end A048513

/-! ## A048513.P5984077302622958421

`A048505(eq[8, A002262(n)])`
-/

namespace A048513.P5984077302622958421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048513.P5984077302622958421

namespace A048513

/-- `A048505(eq[8, A002262(n)])` -/
def P5984077302622958421.Spec : Prop :=
  ∀ n, P5984077302622958421.a n = A048513 n

end A048513

/-!
# A048514: a(n) = T(0,n)+T(1,n-1)+...+T(n,0), array T given by A048505.

The programs for A048514, the canonical program `A048514.P8847273077290275670` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048514 has offset 0).

The definition of A048514 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048514.P8847273077290275670

`ogf((1-7x+25x^2-46x^3+37x^4-8x^5)/(1-10x+42x^2-96x^3+129x^4-102x^5+44x^6-8x^7))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048514

/-- `ogf((1-7x+25x^2-46x^3+37x^4-8x^5)/(1-10x+42x^2-96x^3+129x^4-102x^5+44x^6-8x^7))` -/
def P8847273077290275670.Spec : Prop :=
  ∀ n, P8847273077290275670.a n = A048514 n

theorem P8847273077290275670.correct : P8847273077290275670.Spec := by
  intro n
  simp only [A048514]

end A048514

/-! ## A048514.P5552065461441350087

`∑[A001793(n+1)-n*(n+2)]`
-/

namespace A048514.P5552065461441350087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001793 (n + 1) - (n * (n + 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048514.P5552065461441350087

namespace A048514

/-- `∑[A001793(n+1)-n*(n+2)]` -/
def P5552065461441350087.Spec : Prop :=
  ∀ n, P5552065461441350087.a n = A048514 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5552065461441350087.correct : P5552065461441350087.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048514, Nat.add_sub_cancel, A048514.P5552065461441350087.f1, A048514.P5552065461441350087.a, A048514.P8847273077290275670.a, A001793, A001793.P3369788768665076817.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -7, 25, -46, 37, -8] [1, -10, 42, -96, 129, -102, 44, -8] [1] [1, -10, 42, -96, 129, -102, 44, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A048514

/-! ## A048514.P7886496178614260794

`∑[∑[A084851(n)]-A005563(n)]`
-/

namespace A048514.P7886496178614260794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084851 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048514.P7886496178614260794

namespace A048514

/-- `∑[∑[A084851(n)]-A005563(n)]` -/
def P7886496178614260794.Spec : Prop :=
  ∀ n, P7886496178614260794.a n = A048514 n

end A048514

/-! ## A048514.P5087732559132694486

`∑[Δ[A001788(n)]-A005563(n)]`
-/

namespace A048514.P5087732559132694486
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048514.P5087732559132694486

namespace A048514

/-- `∑[Δ[A001788(n)]-A005563(n)]` -/
def P5087732559132694486.Spec : Prop :=
  ∀ n, P5087732559132694486.a n = A048514 n

end A048514

/-! ## A048514.P8420847617534020796

`∑[Δ[A048506(n)]-A005563(n)]`
-/

namespace A048514.P8420847617534020796
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048506 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048514.P8420847617534020796

namespace A048514

/-- `∑[Δ[A048506(n)]-A005563(n)]` -/
def P8420847617534020796.Spec : Prop :=
  ∀ n, P8420847617534020796.a n = A048514 n

end A048514

/-! ## A048514.P7026123624214304406

`A001788(n+1)-∑[A005563(n)]`
-/

namespace A048514.P7026123624214304406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048514.P7026123624214304406

namespace A048514

/-- `A001788(n+1)-∑[A005563(n)]` -/
def P7026123624214304406.Spec : Prop :=
  ∀ n, P7026123624214304406.a n = A048514 n

end A048514

/-! ## A048514.P12630137362731473465

`Δ[A052481(n)]-∑[A005563(n)]`
-/

namespace A048514.P12630137362731473465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052481 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A048514.P12630137362731473465

namespace A048514

/-- `Δ[A052481(n)]-∑[A005563(n)]` -/
def P12630137362731473465.Spec : Prop :=
  ∀ n, P12630137362731473465.a n = A048514 n

end A048514

/-!
# A048515: a(n) = T(n,n), array T given by A048505.

The programs for A048515, the canonical program `A048515.P6923430101304562401` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048515 has offset 0).

The definition of A048515 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048515.P6923430101304562401

`(9*n²+n)*2^(n-2)-n²+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048515

/-- `(9*n²+n)*2^(n-2)-n²+1` -/
def P6923430101304562401.Spec : Prop :=
  ∀ n, P6923430101304562401.a n = (A048515 n : ℚ)

end A048515

/-! ## A048515.P659198047058386085

`ogf((1-4x+23x^2-53x^3+43x^4-8x^5)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))`
-/

namespace A048515.P659198047058386085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 23, -53, 43, -8] [1, -9, 33, -63, 66, -36, 8] n

end

end A048515.P659198047058386085

namespace A048515

/-- `ogf((1-4x+23x^2-53x^3+43x^4-8x^5)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))` -/
def P659198047058386085.Spec : Prop :=
  ∀ n, P659198047058386085.a n = A048515 n

end A048515

/-! ## A048515.P13744378893836281046

`A048505(∑[4*n])`
-/

namespace A048515.P13744378893836281046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048515.P13744378893836281046

namespace A048515

/-- `A048505(∑[4*n])` -/
def P13744378893836281046.Spec : Prop :=
  ∀ n, P13744378893836281046.a n = A048515 n

end A048515

/-! ## A048515.P5216446323369361

`record[A003982(n)*A048505(n)]`
-/

namespace A048515.P5216446323369361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A048505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048515.P5216446323369361

namespace A048515

/-- `record[A003982(n)*A048505(n)]` -/
def P5216446323369361.Spec : Prop :=
  ∀ n, P5216446323369361.a n = A048515 n

end A048515

/-! ## A048515.P13367618069373114549

`record[gcd(A008482(n), A048505(n))]`
-/

namespace A048515.P13367618069373114549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008482 n) (A048505 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048515.P13367618069373114549

namespace A048515

/-- `record[gcd(A008482(n), A048505(n))]` -/
def P13367618069373114549.Spec : Prop :=
  ∀ n, (P13367618069373114549.a n : ℤ) = A048515 n

end A048515

/-! ## A048515.P5867574297654270056

`record[A048505(n*A077051(n+1))]`
-/

namespace A048515.P5867574297654270056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 ((n : ℤ) * A077051 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048515.P5867574297654270056

namespace A048515

/-- `record[A048505(n*A077051(n+1))]` -/
def P5867574297654270056.Spec : Prop :=
  ∀ n, P5867574297654270056.a n = A048515 n

end A048515

/-!
# A048516: Array T read by diagonals: T(m,n)=number of subsets S of {1,2,3,...,m+n-1} such that |S|>1 and |a-b|>=m for all distinct a and b in S, m=1,2,3,...; n=1,2,3,...

The programs for A048516, there is no canonical definition to state claims against.
-/

/-! ## A048516.P11255669520279312999

`A008292(n+1)%A366898(A392337(n))`
-/

namespace A048516.P11255669520279312999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008292 (n + 1)) (A366898 (A392337 n).toNat)

end

end A048516.P11255669520279312999

/-! ## A048516.P15828692090642414120

`and(A008292(n+1), A316855(A091042(n)))`
-/

namespace A048516.P15828692090642414120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008292 (n + 1)) (A316855 (A091042 n).toNat)

end

end A048516.P15828692090642414120

/-!
# A048517: Primes whose sum of digits is the perfect number 28.

The programs for A048517, the canonical program `A048517.P16047989077348899026` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048517 has offset 1).

The definition of A048517 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5550 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048517.P16047989077348899026

`∩[A062336(n+1), A117674(n+1)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A048517

/-- `∩[A062336(n+1), A117674(n+1)]` -/
def P16047989077348899026.Spec : Prop :=
  ∀ n, (P16047989077348899026.a n : ℤ) = A048517 (n + 1)

theorem P16047989077348899026.correct : P16047989077348899026.Spec := by
  intro n
  simp only [A048517, Nat.add_sub_cancel]

end A048517

/-! ## A048517.P11702116930622404965

`∩[A061237(n+1), A062336(n+1)]`
-/

namespace A048517.P11702116930622404965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062336 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P11702116930622404965

namespace A048517

/-- `∩[A061237(n+1), A062336(n+1)]` -/
def P11702116930622404965.Spec : Prop :=
  ∀ n, (P11702116930622404965.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P9399635769157194632

`∩[A062336(n+1), A211821(n+1)]`
-/

namespace A048517.P9399635769157194632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P9399635769157194632

namespace A048517

/-- `∩[A062336(n+1), A211821(n+1)]` -/
def P9399635769157194632.Spec : Prop :=
  ∀ n, (P9399635769157194632.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P11618175621985437147

`∩[A062336(n+1), A166561(n+1)]`
-/

namespace A048517.P11618175621985437147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P11618175621985437147

namespace A048517

/-- `∩[A062336(n+1), A166561(n+1)]` -/
def P11618175621985437147.Spec : Prop :=
  ∀ n, (P11618175621985437147.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P13807322534772143586

`∩[A061237(n+1), A062338(n+1)]`
-/

namespace A048517.P13807322534772143586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062338 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P13807322534772143586

namespace A048517

/-- `∩[A061237(n+1), A062338(n+1)]` -/
def P13807322534772143586.Spec : Prop :=
  ∀ n, (P13807322534772143586.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P5107824196550804071

`∩[A062336(n+1), A062338(n+1)]`
-/

namespace A048517.P5107824196550804071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062338 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P5107824196550804071

namespace A048517

/-- `∩[A062336(n+1), A062338(n+1)]` -/
def P5107824196550804071.Spec : Prop :=
  ∀ n, (P5107824196550804071.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P11881270567340238441

`∩[A062338(n+1), A117674(n+1)]`
-/

namespace A048517.P11881270567340238441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P11881270567340238441

namespace A048517

/-- `∩[A062338(n+1), A117674(n+1)]` -/
def P11881270567340238441.Spec : Prop :=
  ∀ n, (P11881270567340238441.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P18199753985071918942

`∩[A062338(n+1), A211821(n+1)]`
-/

namespace A048517.P18199753985071918942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P18199753985071918942

namespace A048517

/-- `∩[A062338(n+1), A211821(n+1)]` -/
def P18199753985071918942.Spec : Prop :=
  ∀ n, (P18199753985071918942.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P6739706698956373024

`∩[A062336(n+1), A079130(n+1)]`
-/

namespace A048517.P6739706698956373024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079130 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048517.P6739706698956373024

namespace A048517

/-- `∩[A062336(n+1), A079130(n+1)]` -/
def P6739706698956373024.Spec : Prop :=
  ∀ n, (P6739706698956373024.a n : ℤ) = A048517 (n + 1)

end A048517

/-! ## A048517.P1452034844244844321

`p?[A236751(n+13)+1]`
-/

namespace A048517.P1452034844244844321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236751 (n + 13) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048517.P1452034844244844321

namespace A048517

/-- `p?[A236751(n+13)+1]` -/
def P1452034844244844321.Spec : Prop :=
  ∀ n, P1452034844244844321.a n = A048517 (n + 1)

end A048517

/-! ## A048517.P15528944842262356895

`p?[A017173(A279777(n+1))]`
-/

namespace A048517.P15528944842262356895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017173 (A279777 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048517.P15528944842262356895

namespace A048517

/-- `p?[A017173(A279777(n+1))]` -/
def P15528944842262356895.Spec : Prop :=
  ∀ n, P15528944842262356895.a n = A048517 (n + 1)

end A048517

/-!
# A048519: Prime plus its digit sum equals a prime.

The programs for A048519, the canonical program `A048519.P10135432408505313688` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048519 has offset 1).

The definition of A048519 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1418 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048519.P10135432408505313688

`p?[A047791(n+1)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A048519

/-- `p?[A047791(n+1)]` -/
def P10135432408505313688.Spec : Prop :=
  ∀ n, P10135432408505313688.a n = A048519 (n + 1)

theorem P10135432408505313688.correct : P10135432408505313688.Spec := by
  intro n
  simp only [A048519, Nat.add_sub_cancel]

end A048519

/-! ## A048519.P7489022771994157282

`∩[A000040(n+1), A047791(n+1)]`
-/

namespace A048519.P7489022771994157282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P7489022771994157282

namespace A048519

/-- `∩[A000040(n+1), A047791(n+1)]` -/
def P7489022771994157282.Spec : Prop :=
  ∀ n, (P7489022771994157282.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P926876440330000283

`∩[A004139(n+1), A047791(n+1)]`
-/

namespace A048519.P926876440330000283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P926876440330000283

namespace A048519

/-- `∩[A004139(n+1), A047791(n+1)]` -/
def P926876440330000283.Spec : Prop :=
  ∀ n, (P926876440330000283.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P18040616646322624226

`∩[A045319(n+1), A047791(n+1)]`
-/

namespace A048519.P18040616646322624226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P18040616646322624226

namespace A048519

/-- `∩[A045319(n+1), A047791(n+1)]` -/
def P18040616646322624226.Spec : Prop :=
  ∀ n, (P18040616646322624226.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P15551577660041943354

`∩[A045344(n+1), A047791(n+1)]`
-/

namespace A048519.P15551577660041943354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P15551577660041943354

namespace A048519

/-- `∩[A045344(n+1), A047791(n+1)]` -/
def P15551577660041943354.Spec : Prop :=
  ∀ n, (P15551577660041943354.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P17217559773897830650

`∩[A047791(n+1), A051948(n+1)]`
-/

namespace A048519.P17217559773897830650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P17217559773897830650

namespace A048519

/-- `∩[A047791(n+1), A051948(n+1)]` -/
def P17217559773897830650.Spec : Prop :=
  ∀ n, (P17217559773897830650.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P14235509446452656398

`∩[A047791(n+1), A064728(n+1)]`
-/

namespace A048519.P14235509446452656398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P14235509446452656398

namespace A048519

/-- `∩[A047791(n+1), A064728(n+1)]` -/
def P14235509446452656398.Spec : Prop :=
  ∀ n, (P14235509446452656398.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P1550328849978636948

`∩[A047791(n+1), A065091(n+1)]`
-/

namespace A048519.P1550328849978636948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P1550328849978636948

namespace A048519

/-- `∩[A047791(n+1), A065091(n+1)]` -/
def P1550328849978636948.Spec : Prop :=
  ∀ n, (P1550328849978636948.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P6482173147243050959

`∩[A047791(n+1), A065396(n+1)]`
-/

namespace A048519.P6482173147243050959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P6482173147243050959

namespace A048519

/-- `∩[A047791(n+1), A065396(n+1)]` -/
def P6482173147243050959.Spec : Prop :=
  ∀ n, (P6482173147243050959.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P1188726523740293977

`∩[A047791(n+1), A075763(n+1)]`
-/

namespace A048519.P1188726523740293977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P1188726523740293977

namespace A048519

/-- `∩[A047791(n+1), A075763(n+1)]` -/
def P1188726523740293977.Spec : Prop :=
  ∀ n, (P1188726523740293977.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P12905187665310048279

`∩[A047791(n+1), A116974(n+1)]`
-/

namespace A048519.P12905187665310048279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P12905187665310048279

namespace A048519

/-- `∩[A047791(n+1), A116974(n+1)]` -/
def P12905187665310048279.Spec : Prop :=
  ∀ n, (P12905187665310048279.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P2288719029188154796

`∩[A047791(n+1), A119449(n+1)]`
-/

namespace A048519.P2288719029188154796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119449 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P2288719029188154796

namespace A048519

/-- `∩[A047791(n+1), A119449(n+1)]` -/
def P2288719029188154796.Spec : Prop :=
  ∀ n, (P2288719029188154796.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P6880805278854516129

`∩[A047791(n+1), A140826(n+1)]`
-/

namespace A048519.P6880805278854516129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P6880805278854516129

namespace A048519

/-- `∩[A047791(n+1), A140826(n+1)]` -/
def P6880805278854516129.Spec : Prop :=
  ∀ n, (P6880805278854516129.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P9110662476267198692

`∩[A047791(n+1), A161346(n+1)]`
-/

namespace A048519.P9110662476267198692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P9110662476267198692

namespace A048519

/-- `∩[A047791(n+1), A161346(n+1)]` -/
def P9110662476267198692.Spec : Prop :=
  ∀ n, (P9110662476267198692.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P13896187592515050170

`∩[A047791(n+1), A161428(n+1)]`
-/

namespace A048519.P13896187592515050170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161428 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P13896187592515050170

namespace A048519

/-- `∩[A047791(n+1), A161428(n+1)]` -/
def P13896187592515050170.Spec : Prop :=
  ∀ n, (P13896187592515050170.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P13077235360350843684

`∩[A047791(n+1), A175787(n+1)]`
-/

namespace A048519.P13077235360350843684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P13077235360350843684

namespace A048519

/-- `∩[A047791(n+1), A175787(n+1)]` -/
def P13077235360350843684.Spec : Prop :=
  ∀ n, (P13077235360350843684.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P7501312526399700384

`∩[A047791(n+1), A182986(n+1)]`
-/

namespace A048519.P7501312526399700384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P7501312526399700384

namespace A048519

/-- `∩[A047791(n+1), A182986(n+1)]` -/
def P7501312526399700384.Spec : Prop :=
  ∀ n, (P7501312526399700384.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P5959284910790253363

`∩[A047791(n+1), A215848(n+1)]`
-/

namespace A048519.P5959284910790253363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P5959284910790253363

namespace A048519

/-- `∩[A047791(n+1), A215848(n+1)]` -/
def P5959284910790253363.Spec : Prop :=
  ∀ n, (P5959284910790253363.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P8905301737613720420

`∩[A047791(n+1), A301987(n+1)]`
-/

namespace A048519.P8905301737613720420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P8905301737613720420

namespace A048519

/-- `∩[A047791(n+1), A301987(n+1)]` -/
def P8905301737613720420.Spec : Prop :=
  ∀ n, (P8905301737613720420.a n : ℤ) = A048519 (n + 1)

end A048519

/-! ## A048519.P2907014284611501960

`∩[A348283(n+1), A047791(n+1)]`
-/

namespace A048519.P2907014284611501960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348283 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048519.P2907014284611501960

namespace A048519

/-- `∩[A348283(n+1), A047791(n+1)]` -/
def P2907014284611501960.Spec : Prop :=
  ∀ n, (P2907014284611501960.a n : ℤ) = A048519 (n + 1)

end A048519

/-!
# A048520: Primes expressible as the sum of a prime plus its digit sum.

The programs for A048520, there is no canonical definition to state claims against.
-/

/-! ## A048520.P9689626470537798306

`p?[or(A316867(n), A320881(n+1))]`
-/

namespace A048520.P9689626470537798306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A316867 n) (A320881 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048520.P9689626470537798306

/-! ## A048520.P13065752000995219253

`p?[or(A320841(2*(n+2)), A320881(n+1))]`
-/

namespace A048520.P13065752000995219253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A320841 (2 * (n + 2))) (A320881 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048520.P13065752000995219253

/-! ## A048520.P15168683569972621454

`p?[A320881(n+1)]`
-/

namespace A048520.P15168683569972621454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048520.P15168683569972621454

/-! ## A048520.P5586393530541362445

`record[A001414(A320881(n+4))]`
-/

namespace A048520.P5586393530541362445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A320881 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048520.P5586393530541362445

/-! ## A048520.P16826122225519404921

`filter[A320881(n+1), A010051(#)]`
-/

namespace A048520.P16826122225519404921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A048520.P16826122225519404921

/-!
# A048521: Primes expressible as the sum of an integer plus its digit sum.

The programs for A048521, there is no canonical definition to state claims against.
-/

/-! ## A048521.P2288821963075875388

`A000040(lt[1, A107740(n+1)+1]+1)`
-/

namespace A048521.P2288821963075875388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107740 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A048521.P2288821963075875388

/-! ## A048521.P8196746817318609814

`p?[A176995(n+1)]`
-/

namespace A048521.P8196746817318609814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048521.P8196746817318609814

/-! ## A048521.P12266716715936152822

`record[A020639(A176995(n+2))]`
-/

namespace A048521.P12266716715936152822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A176995 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P12266716715936152822

/-! ## A048521.P15217843052223459584

`filter[A176995(n+1), A010051(#)]`
-/

namespace A048521.P15217843052223459584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A048521.P15217843052223459584

/-! ## A048521.P16135233612012271138

`∩[A000040(n+1), A176995(n+1)]`
-/

namespace A048521.P16135233612012271138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P16135233612012271138

/-! ## A048521.P6800647093158155008

`∩[A008578(n+1), A176995(n+1)]`
-/

namespace A048521.P6800647093158155008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P6800647093158155008

/-! ## A048521.P3832042530084380753

`∩[A033946(n+1), A176995(n+1)]`
-/

namespace A048521.P3832042530084380753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P3832042530084380753

/-! ## A048521.P11173868030863965679

`∩[A045319(n+1), A176995(n+1)]`
-/

namespace A048521.P11173868030863965679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P11173868030863965679

/-! ## A048521.P4379788841725107632

`∩[A045344(n+1), A176995(n+1)]`
-/

namespace A048521.P4379788841725107632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P4379788841725107632

/-! ## A048521.P13704987179510658680

`∩[A158611(n+1), A176995(n+1)]`
-/

namespace A048521.P13704987179510658680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P13704987179510658680

/-! ## A048521.P17445467120968518863

`∩[A176995(n+1), A182986(n+1)]`
-/

namespace A048521.P17445467120968518863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048521.P17445467120968518863

/-! ## A048521.P18202713031710598823

`p?[comp[A006378(n+1)]]`
-/

namespace A048521.P18202713031710598823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006378 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A048521.P18202713031710598823

/-! ## A048521.P15581445428235588799

`record[p?[A062028(n)]]`
-/

namespace A048521.P15581445428235588799
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P15581445428235588799

/-! ## A048521.P14902848849821556096

`record[p?[A007953(n)+n]]`
-/

namespace A048521.P14902848849821556096
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P14902848849821556096

/-! ## A048521.P17355899848801477107

`record[A020639(A062028(n+1))]`
-/

namespace A048521.P17355899848801477107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A062028 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P17355899848801477107

/-! ## A048521.P5347355044100158597

`record[A014963(A062028(n+1))]`
-/

namespace A048521.P5347355044100158597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A062028 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P5347355044100158597

/-! ## A048521.P15242428560926710540

`filter[A176995(n+1), A080339(#)]`
-/

namespace A048521.P15242428560926710540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A048521.P15242428560926710540

/-! ## A048521.P14046490346912633750

`record[A014963(A007953(n+1)+1+n)]`
-/

namespace A048521.P14046490346912633750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A007953 (n + 1) + 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P14046490346912633750

/-! ## A048521.P8307967341962414235

`record[A006530(A014963(∑{digits}[n+2, #]+2+n))]`
-/

namespace A048521.P8307967341962414235
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A014963 (((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum + 2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048521.P8307967341962414235

/-! ## A048521.P8846475715230829972

`eq[n, char[A062028(n)]*A051697(n)]`
-/

namespace A048521.P8846475715230829972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A051697 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048521.P8846475715230829972

/-!
# A048523: Primes for which only one iteration of 'Prime plus its digit sum equals a prime' is possible.

The programs for A048523, there is no canonical definition to state claims against.
-/

/-! ## A048523.P4729077387208457788

`A048519(A037918(n+2)+A018843(3*n+2))`
-/

namespace A048523.P4729077387208457788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048519 (A037918 (n + 2) + A018843 (3 * n + 2)).toNat

end

end A048523.P4729077387208457788

/-! ## A048523.P5068647092551161150

`A048519(A078174(n+1)%A070272(n+1))`
-/

namespace A048523.P5068647092551161150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048519 (Int.tmod (A078174 (n + 1)) (A070272 (n + 1))).toNat

end

end A048523.P5068647092551161150

/-! ## A048523.P1351877553896588058

`∩[A340104(n+1), A048519(A002113(n+2))]`
-/

namespace A048523.P1351877553896588058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340104 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048519 (A002113 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048523.P1351877553896588058

/-!
# A048524: Primes for which only two iterations of 'Prime plus its digit sum equals a prime' are possible.

The programs for A048524, there is no canonical definition to state claims against.
-/

/-! ## A048524.P3813477339379639098

`A320882(A020658(n+1)%A320883(n+1))`
-/

namespace A048524.P3813477339379639098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320882 (Int.tmod (A020658 (n + 1)) (A320883 (n + 1))).toNat

end

end A048524.P3813477339379639098

/-! ## A048524.P9319167001858202877

`A320882(A020658(n+1)^A160941(n+1))`
-/

namespace A048524.P9319167001858202877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320882 (SequenceMachineLib.roundAway ((A020658 (n + 1) : ℚ) ^ (A160941 (n + 1) : ℤ))).toNat

end

end A048524.P9319167001858202877

/-! ## A048524.P10234468244082253666

`∩[A320882(n+1), A391005(n+1)]`
-/

namespace A048524.P10234468244082253666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320882 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048524.P10234468244082253666

/-!
# A048528: Primes expressible in two ways as the sum of an integer and its digit sum.

The programs for A048528, there is no canonical definition to state claims against.
-/

/-! ## A048528.P12684623112251142114

`A065091(eq[2, A107740(n+1)])`
-/

namespace A048528.P12684623112251142114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048528.P12684623112251142114

/-! ## A048528.P9278223120991298742

`p?[A230094(n+1)]`
-/

namespace A048528.P9278223120991298742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048528.P9278223120991298742

/-! ## A048528.P4370631366242799522

`∩[A000040(n+1), A230094(n+1)]`
-/

namespace A048528.P4370631366242799522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P4370631366242799522

/-! ## A048528.P17094680303366542550

`∩[A004139(n+1), A230094(n+1)]`
-/

namespace A048528.P17094680303366542550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P17094680303366542550

/-! ## A048528.P9183630572987278758

`∩[A006005(n+1), A230094(n+1)]`
-/

namespace A048528.P9183630572987278758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P9183630572987278758

/-! ## A048528.P14153381135686396101

`∩[A008578(n+1), A230094(n+1)]`
-/

namespace A048528.P14153381135686396101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P14153381135686396101

/-! ## A048528.P1399718415591731365

`∩[A033946(n+1), A230094(n+1)]`
-/

namespace A048528.P1399718415591731365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P1399718415591731365

/-! ## A048528.P12473801164116882708

`∩[A045319(n+1), A230094(n+1)]`
-/

namespace A048528.P12473801164116882708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P12473801164116882708

/-! ## A048528.P14497007178642648311

`∩[A045344(n+1), A230094(n+1)]`
-/

namespace A048528.P14497007178642648311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P14497007178642648311

/-! ## A048528.P13447851114622539259

`∩[A046022(n+1), A230094(n+1)]`
-/

namespace A048528.P13447851114622539259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P13447851114622539259

/-! ## A048528.P3344564068529809796

`∩[A048521(n+1), A230094(n+1)]`
-/

namespace A048528.P3344564068529809796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P3344564068529809796

/-! ## A048528.P17642181418378332360

`∩[A051948(n+1), A230094(n+1)]`
-/

namespace A048528.P17642181418378332360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P17642181418378332360

/-! ## A048528.P5565925055039735451

`∩[A053813(n+1), A230094(n+1)]`
-/

namespace A048528.P5565925055039735451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P5565925055039735451

/-! ## A048528.P16937375542167425560

`∩[A062972(n+1), A230094(n+1)]`
-/

namespace A048528.P16937375542167425560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P16937375542167425560

/-! ## A048528.P5403394824815256344

`∩[A065091(n+1), A230094(n+1)]`
-/

namespace A048528.P5403394824815256344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P5403394824815256344

/-! ## A048528.P2912138650787436268

`∩[A065376(n+1), A230094(n+1)]`
-/

namespace A048528.P2912138650787436268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P2912138650787436268

/-! ## A048528.P2777581591785040054

`∩[A065396(n+1), A230094(n+1)]`
-/

namespace A048528.P2777581591785040054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P2777581591785040054

/-! ## A048528.P16010342994492026626

`∩[A067126(n+1), A230094(n+1)]`
-/

namespace A048528.P16010342994492026626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P16010342994492026626

/-! ## A048528.P6185452271575081426

`∩[A071621(n+1), A230094(n+1)]`
-/

namespace A048528.P6185452271575081426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P6185452271575081426

/-! ## A048528.P13151211718028642464

`∩[A078138(n+1), A230094(n+1)]`
-/

namespace A048528.P13151211718028642464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048528.P13151211718028642464

/-!
# A048529: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 0's.

The programs for A048529, there is no canonical definition to state claims against.
-/

/-! ## A048529.P6618784104720086172

`floor(sqrt(A048530(n+1)))`
-/

namespace A048529.P6618784104720086172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048530 (n + 1))

end

end A048529.P6618784104720086172

/-! ## A048529.P17212827681764845847

`round(sqrt(A048530(n+1)-A000217(n)))`
-/

namespace A048529.P17212827681764845847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048530 (n + 1) - A000217 n : ℝ))

end

end A048529.P17212827681764845847

/-! ## A048529.P2755052437208836746

`round(sqrt(A048530(n+1)-A000384(n)))`
-/

namespace A048529.P2755052437208836746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048530 (n + 1) - A000384 n : ℝ))

end

end A048529.P2755052437208836746

/-! ## A048529.P6020506078897827268

`round(sqrt(A048530(n+1)-A002262(n)))`
-/

namespace A048529.P6020506078897827268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048530 (n + 1) - A002262 n : ℝ))

end

end A048529.P6020506078897827268

/-! ## A048529.P4859987826145960218

`round(sqrt(A048530(n+1)-A002378(n)))`
-/

namespace A048529.P4859987826145960218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048530 (n + 1) - A002378 n : ℝ))

end

end A048529.P4859987826145960218

/-!
# A048530: Smallest oblong (promic) number containing exactly n 0's.

The programs for A048530, there is no canonical definition to state claims against.
-/

/-! ## A048530.P18289724313649659550

`A048529(n+1)+A048529(n+1)²`
-/

namespace A048530.P18289724313649659550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048529 (n + 1) + A048529 (n + 1) ^ 2

end

end A048530.P18289724313649659550

/-! ## A048530.P9972367838716460715

`(A054977(n)+A048529(n+1))*A048529(n+1)`
-/

namespace A048530.P9972367838716460715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054977 n + A048529 (n + 1)) * A048529 (n + 1)

end

end A048530.P9972367838716460715

/-! ## A048530.P17323414728019163774

`(A057427(n)+A048529(n+1))*A048529(n+1)`
-/

namespace A048530.P17323414728019163774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + A048529 (n + 1)) * A048529 (n + 1)

end

end A048530.P17323414728019163774

/-! ## A048530.P2203764867475694105

`lcm(A262681(n)+A048529(n+1), A048529(n+1))`
-/

namespace A048530.P2203764867475694105
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A262681 n + A048529 (n + 1)) (A048529 (n + 1))

end

end A048530.P2203764867475694105

/-! ## A048530.P4674768514832280128

`(A048529(n+1)+A014963(10*(n+2)))*A048529(n+1)`
-/

namespace A048530.P4674768514832280128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048529 (n + 1) + A014963 (10 * (n + 2))) * A048529 (n + 1)

end

end A048530.P4674768514832280128

/-!
# A048531: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 1's.

The programs for A048531, there is no canonical definition to state claims against.
-/

/-! ## A048531.P1850053280460466517

`floor(sqrt(A048532(n+1)))`
-/

namespace A048531.P1850053280460466517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048532 (n + 1))

end

end A048531.P1850053280460466517

/-! ## A048531.P14952139886929899499

`round(sqrt(A048532(n+1)-A000217(n)))`
-/

namespace A048531.P14952139886929899499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048532 (n + 1) - A000217 n : ℝ))

end

end A048531.P14952139886929899499

/-! ## A048531.P17215916569526154736

`round(sqrt(A048532(n+1)-A000384(n)))`
-/

namespace A048531.P17215916569526154736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048532 (n + 1) - A000384 n : ℝ))

end

end A048531.P17215916569526154736

/-! ## A048531.P10402051188620769134

`round(sqrt(A048532(n+1)-A002262(n)))`
-/

namespace A048531.P10402051188620769134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048532 (n + 1) - A002262 n : ℝ))

end

end A048531.P10402051188620769134

/-! ## A048531.P14737665499995944267

`round(sqrt(A048532(n+1)-A002378(n)))`
-/

namespace A048531.P14737665499995944267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048532 (n + 1) - A002378 n : ℝ))

end

end A048531.P14737665499995944267

/-!
# A048532: Smallest oblong (promic) number containing exactly n 1's.

The programs for A048532, there is no canonical definition to state claims against.
-/

/-! ## A048532.P1430901955065206606

`A048531(n+1)+A048531(n+1)²`
-/

namespace A048532.P1430901955065206606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048531 (n + 1) + A048531 (n + 1) ^ 2

end

end A048532.P1430901955065206606

/-! ## A048532.P17494385267626495267

`(A262681(n)+A048531(n+1))*A048531(n+1)`
-/

namespace A048532.P17494385267626495267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048531 (n + 1)) * A048531 (n + 1)

end

end A048532.P17494385267626495267

/-! ## A048532.P9205589027377578779

`(A057427(3*(n+1))+A048531(n+1))*A048531(n+1)`
-/

namespace A048532.P9205589027377578779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 (3 * (n + 1)) + A048531 (n + 1)) * A048531 (n + 1)

end

end A048532.P9205589027377578779

/-! ## A048532.P1031032824546795808

`(A048531(n+1)+A014963(A000384(n+1)))*A048531(n+1)`
-/

namespace A048532.P1031032824546795808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048531 (n + 1) + A014963 (A000384 (n + 1)).toNat) * A048531 (n + 1)

end

end A048532.P1031032824546795808

/-!
# A048533: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 2's.

The programs for A048533, there is no canonical definition to state claims against.
-/

/-! ## A048533.P13043206357832343798

`floor(sqrt(A048534(n+1)))`
-/

namespace A048533.P13043206357832343798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048534 (n + 1))

end

end A048533.P13043206357832343798

/-! ## A048533.P18071323591051918217

`round(sqrt(A048534(n+1)-A000217(n)))`
-/

namespace A048533.P18071323591051918217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048534 (n + 1) - A000217 n : ℝ))

end

end A048533.P18071323591051918217

/-! ## A048533.P9246587194465852248

`round(sqrt(A048534(n+1)-A000384(n)))`
-/

namespace A048533.P9246587194465852248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048534 (n + 1) - A000384 n : ℝ))

end

end A048533.P9246587194465852248

/-! ## A048533.P13543310104576662809

`round(sqrt(A048534(n+1)-A002262(n)))`
-/

namespace A048533.P13543310104576662809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048534 (n + 1) - A002262 n : ℝ))

end

end A048533.P13543310104576662809

/-! ## A048533.P14558028000450947397

`round(sqrt(A048534(n+1)-A002378(n)))`
-/

namespace A048533.P14558028000450947397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048534 (n + 1) - A002378 n : ℝ))

end

end A048533.P14558028000450947397

/-!
# A048534: Smallest oblong (promic) number containing exactly n 2's.

The programs for A048534, there is no canonical definition to state claims against.
-/

/-! ## A048534.P16785711565306134138

`A048533(n+1)+A048533(n+1)²`
-/

namespace A048534.P16785711565306134138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048533 (n + 1) + A048533 (n + 1) ^ 2

end

end A048534.P16785711565306134138

/-! ## A048534.P7301100788126337731

`(A048533(n+1)-A033999(2*n+1))*A048533(n+1)`
-/

namespace A048534.P7301100788126337731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048533 (n + 1) - A033999 (2 * n + 1)) * A048533 (n + 1)

end

end A048534.P7301100788126337731

/-! ## A048534.P2721209902679407395

`(A097325(A022004(n+1))+A048533(n+1))*A048533(n+1)`
-/

namespace A048534.P2721209902679407395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097325 (A022004 (n + 1)).toNat + A048533 (n + 1)) * A048533 (n + 1)

end

end A048534.P2721209902679407395

/-! ## A048534.P14453170788761426804

`(A048533(n+1)-A008836(A026424(n+1)))*A048533(n+1)`
-/

namespace A048534.P14453170788761426804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048533 (n + 1) - A008836 (A026424 (n + 1)).toNat) * A048533 (n + 1)

end

end A048534.P14453170788761426804

/-!
# A048535: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 3's.

The programs for A048535, there is no canonical definition to state claims against.
-/

/-! ## A048535.P4302948525242628312

`floor(sqrt(A048536(n+1)))`
-/

namespace A048535.P4302948525242628312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048536 (n + 1))

end

end A048535.P4302948525242628312

/-! ## A048535.P692653052378343205

`round(sqrt(A048536(n+1)-A000217(n)))`
-/

namespace A048535.P692653052378343205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048536 (n + 1) - A000217 n : ℝ))

end

end A048535.P692653052378343205

/-! ## A048535.P14207837293266072294

`round(sqrt(A048536(n+1)-A002378(n)))`
-/

namespace A048535.P14207837293266072294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048536 (n + 1) - A002378 n : ℝ))

end

end A048535.P14207837293266072294

/-! ## A048535.P3172459894861601897

`round(sqrt(A048536(n+1)-A048529(n+1)))`
-/

namespace A048535.P3172459894861601897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048536 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048535.P3172459894861601897

/-! ## A048535.P14816818632328492756

`round(sqrt(A048536(n+1)-A048533(n+1)))`
-/

namespace A048535.P14816818632328492756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048536 (n + 1) - A048533 (n + 1) : ℝ))

end

end A048535.P14816818632328492756

/-!
# A048536: Smallest oblong (promic) number containing exactly n 3's.

The programs for A048536, there is no canonical definition to state claims against.
-/

/-! ## A048536.P1499370153716360977

`A048535(n+1)+A048535(n+1)²`
-/

namespace A048536.P1499370153716360977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048535 (n + 1) + A048535 (n + 1) ^ 2

end

end A048536.P1499370153716360977

/-! ## A048536.P5680863244102447989

`(A262681(n)+A048535(n+1))*A048535(n+1)`
-/

namespace A048536.P5680863244102447989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048535 (n + 1)) * A048535 (n + 1)

end

end A048536.P5680863244102447989

/-! ## A048536.P11293407410485487661

`(A057427(3*(n+1))+A048535(n+1))*A048535(n+1)`
-/

namespace A048536.P11293407410485487661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 (3 * (n + 1)) + A048535 (n + 1)) * A048535 (n + 1)

end

end A048536.P11293407410485487661

/-! ## A048536.P11732620802851855764

`(A054977(A002385(n+1))+A048535(n+1))*A048535(n+1)`
-/

namespace A048536.P11732620802851855764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054977 (A002385 (n + 1)).toNat + A048535 (n + 1)) * A048535 (n + 1)

end

end A048536.P11732620802851855764

/-!
# A048537: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 4's.

The programs for A048537, there is no canonical definition to state claims against.
-/

/-! ## A048537.P11921676923667955914

`floor(sqrt(A048538(n+1)))`
-/

namespace A048537.P11921676923667955914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048538 (n + 1))

end

end A048537.P11921676923667955914

/-! ## A048537.P1374139407266292579

`round(sqrt(A048538(n+1)-A000217(n)))`
-/

namespace A048537.P1374139407266292579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048538 (n + 1) - A000217 n : ℝ))

end

end A048537.P1374139407266292579

/-! ## A048537.P1895545814862433736

`round(sqrt(A048538(n+1)-A002378(n)))`
-/

namespace A048537.P1895545814862433736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048538 (n + 1) - A002378 n : ℝ))

end

end A048537.P1895545814862433736

/-! ## A048537.P3799594203698566946

`round(sqrt(A048538(n+1)-A048529(n+1)))`
-/

namespace A048537.P3799594203698566946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048538 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048537.P3799594203698566946

/-! ## A048537.P8792683539892902582

`round(sqrt(A048538(n+1)-A048533(n+1)))`
-/

namespace A048537.P8792683539892902582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048538 (n + 1) - A048533 (n + 1) : ℝ))

end

end A048537.P8792683539892902582

/-!
# A048538: Smallest oblong (promic) number containing exactly n 4's.

The programs for A048538, there is no canonical definition to state claims against.
-/

/-! ## A048538.P5579024042129954054

`A048537(n+1)+A048537(n+1)²`
-/

namespace A048538.P5579024042129954054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048537 (n + 1) + A048537 (n + 1) ^ 2

end

end A048538.P5579024042129954054

/-! ## A048538.P16388593277209453183

`(A262681(n)+A048537(n+1))*A048537(n+1)`
-/

namespace A048538.P16388593277209453183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048537 (n + 1)) * A048537 (n + 1)

end

end A048538.P16388593277209453183

/-! ## A048538.P991473036296083371

`lcm(A278657(n)+A048537(n+1), A048537(n+1))`
-/

namespace A048538.P991473036296083371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A278657 n + A048537 (n + 1)) (A048537 (n + 1))

end

end A048538.P991473036296083371

/-! ## A048538.P2769668695080292473

`(A048537(n+1)+A005117(abs((-1)^n)))*A048537(n+1)`
-/

namespace A048538.P2769668695080292473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048537 (n + 1) + A005117 |(-1) ^ n|.toNat) * A048537 (n + 1)

end

end A048538.P2769668695080292473

/-! ## A048538.P8127051559457427629

`(A048537(n+1)+A001221(A140513(n)))*A048537(n+1)`
-/

namespace A048538.P8127051559457427629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048537 (n + 1) + A001221 (A140513 n).toNat) * A048537 (n + 1)

end

end A048538.P8127051559457427629

/-!
# A048539: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 5's.

The programs for A048539, there is no canonical definition to state claims against.
-/

/-! ## A048539.P13513555817615769291

`floor(sqrt(A048540(n+1)))`
-/

namespace A048539.P13513555817615769291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048540 (n + 1))

end

end A048539.P13513555817615769291

/-! ## A048539.P6518153507842662823

`round(sqrt(A048540(n+1)-A000217(n)))`
-/

namespace A048539.P6518153507842662823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048540 (n + 1) - A000217 n : ℝ))

end

end A048539.P6518153507842662823

/-! ## A048539.P7552286334378798538

`round(sqrt(A048540(n+1)-A002378(n)))`
-/

namespace A048539.P7552286334378798538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048540 (n + 1) - A002378 n : ℝ))

end

end A048539.P7552286334378798538

/-! ## A048539.P8068622501232670836

`round(sqrt(A048540(n+1)-A048529(n+1)))`
-/

namespace A048539.P8068622501232670836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048540 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048539.P8068622501232670836

/-! ## A048539.P16385170796415908619

`round(sqrt(A048540(n+1)-A048533(n+1)))`
-/

namespace A048539.P16385170796415908619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048540 (n + 1) - A048533 (n + 1) : ℝ))

end

end A048539.P16385170796415908619

/-!
# A048540: Smallest oblong (promic) number containing exactly n 5's.

The programs for A048540, there is no canonical definition to state claims against.
-/

/-! ## A048540.P4668938001894767807

`A048539(n+1)+A048539(n+1)²`
-/

namespace A048540.P4668938001894767807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048539 (n + 1) + A048539 (n + 1) ^ 2

end

end A048540.P4668938001894767807

/-! ## A048540.P5634745253714148624

`(A048539(n+1)+1)*A048539(C(n+1, n))`
-/

namespace A048540.P5634745253714148624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048539 (n + 1) + 1) * A048539 (Nat.choose (n + 1) n)

end

end A048540.P5634745253714148624

/-! ## A048540.P16441508186154832954

`(A262681(n)+A048539(n+1))*A048539(n+1)`
-/

namespace A048540.P16441508186154832954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048539 (n + 1)) * A048539 (n + 1)

end

end A048540.P16441508186154832954

/-! ## A048540.P8251824479362280351

`(A048539(n+1)+1)*A048539(n+1)*A361338(n)`
-/

namespace A048540.P8251824479362280351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048539 (n + 1) + 1) * (A048539 (n + 1) * A361338 n)

end

end A048540.P8251824479362280351

/-! ## A048540.P12063376410782627443

`(A057427(3*(n+1))+A048539(n+1))*A048539(n+1)`
-/

namespace A048540.P12063376410782627443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 (3 * (n + 1)) + A048539 (n + 1)) * A048539 (n + 1)

end

end A048540.P12063376410782627443

/-!
# A048541: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 6's.

The programs for A048541, there is no canonical definition to state claims against.
-/

/-! ## A048541.P3283474575764865803

`floor(sqrt(A048542(n+1)))`
-/

namespace A048541.P3283474575764865803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048542 (n + 1))

end

end A048541.P3283474575764865803

/-! ## A048541.P18428761548929367068

`round(sqrt(A048542(n+1)-A000217(n)))`
-/

namespace A048541.P18428761548929367068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048542 (n + 1) - A000217 n : ℝ))

end

end A048541.P18428761548929367068

/-! ## A048541.P759702113118807196

`round(sqrt(A048542(n+1)-A002378(n)))`
-/

namespace A048541.P759702113118807196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048542 (n + 1) - A002378 n : ℝ))

end

end A048541.P759702113118807196

/-! ## A048541.P8935387403043415695

`round(sqrt(A048542(n+1)-A048529(n+1)))`
-/

namespace A048541.P8935387403043415695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048542 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048541.P8935387403043415695

/-! ## A048541.P7070221520081820704

`round(sqrt(A048542(n+1)-A048533(n+1)))`
-/

namespace A048541.P7070221520081820704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048542 (n + 1) - A048533 (n + 1) : ℝ))

end

end A048541.P7070221520081820704

/-!
# A048542: Smallest oblong (promic) number containing exactly n 6's.

The programs for A048542, there is no canonical definition to state claims against.
-/

/-! ## A048542.P4429013785113134527

`A048541(n+1)+A048541(n+1)²`
-/

namespace A048542.P4429013785113134527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048541 (n + 1) + A048541 (n + 1) ^ 2

end

end A048542.P4429013785113134527

/-! ## A048542.P12085228666367446365

`(A262681(n)+A048541(n+1))*A048541(n+1)`
-/

namespace A048542.P12085228666367446365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048541 (n + 1)) * A048541 (n + 1)

end

end A048542.P12085228666367446365

/-! ## A048542.P2713917371558360025

`(A048541(n+1)+A014963(15*(n+1)))*A048541(n+1)`
-/

namespace A048542.P2713917371558360025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048541 (n + 1) + A014963 (15 * (n + 1))) * A048541 (n + 1)

end

end A048542.P2713917371558360025

/-!
# A048543: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 7's.

The programs for A048543, there is no canonical definition to state claims against.
-/

/-! ## A048543.P11948386769180248013

`floor(sqrt(A048544(n+1)))`
-/

namespace A048543.P11948386769180248013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048544 (n + 1))

end

end A048543.P11948386769180248013

/-! ## A048543.P5553184749048692429

`round(sqrt(A048544(n+1)-A000217(n)))`
-/

namespace A048543.P5553184749048692429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048544 (n + 1) - A000217 n : ℝ))

end

end A048543.P5553184749048692429

/-! ## A048543.P14768564651138699402

`round(sqrt(A048544(n+1)-A002378(n)))`
-/

namespace A048543.P14768564651138699402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048544 (n + 1) - A002378 n : ℝ))

end

end A048543.P14768564651138699402

/-! ## A048543.P12066904226560904806

`round(sqrt(A048544(n+1)-A048529(n+1)))`
-/

namespace A048543.P12066904226560904806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048544 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048543.P12066904226560904806

/-! ## A048543.P4520418292185989441

`round(sqrt(A048544(n+1)-A048531(n+1)))`
-/

namespace A048543.P4520418292185989441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048544 (n + 1) - A048531 (n + 1) : ℝ))

end

end A048543.P4520418292185989441

/-!
# A048544: Smallest oblong (promic) number containing exactly n 7's.

The programs for A048544, there is no canonical definition to state claims against.
-/

/-! ## A048544.P17315659656035739794

`2*C(A048543(n+1)+1, 2)`
-/

namespace A048544.P17315659656035739794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A048543 (n + 1) + 1).toNat 2

end

end A048544.P17315659656035739794

/-! ## A048544.P16352992303745789634

`(A048543(n+1)+A001221(A007645(n+2)))*A048543(n+1)`
-/

namespace A048544.P16352992303745789634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048543 (n + 1) + A001221 (A007645 (n + 2)).toNat) * A048543 (n + 1)

end

end A048544.P16352992303745789634

/-! ## A048544.P11625759592984713967

`A000027(A048543(n+1)+1)*A048543(n+1)`
-/

namespace A048544.P11625759592984713967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A048543 (n + 1) + 1).toNat * A048543 (n + 1)

end

end A048544.P11625759592984713967

/-!
# A048545: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 8's.

The programs for A048545, there is no canonical definition to state claims against.
-/

/-! ## A048545.P12328592513933200249

`floor(sqrt(A048546(n+1)))`
-/

namespace A048545.P12328592513933200249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048546 (n + 1))

end

end A048545.P12328592513933200249

/-! ## A048545.P5996879175737532560

`round(sqrt(A048546(n+1)-A000217(n)))`
-/

namespace A048545.P5996879175737532560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048546 (n + 1) - A000217 n : ℝ))

end

end A048545.P5996879175737532560

/-! ## A048545.P5804156976202747194

`round(sqrt(A048546(n+1)-A002378(n)))`
-/

namespace A048545.P5804156976202747194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048546 (n + 1) - A002378 n : ℝ))

end

end A048545.P5804156976202747194

/-! ## A048545.P9159368779592988396

`round(sqrt(A048546(n+1)-A048529(n+1)))`
-/

namespace A048545.P9159368779592988396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048546 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048545.P9159368779592988396

/-! ## A048545.P18096067768254503245

`round(sqrt(A048546(n+1)-A048531(n+1)))`
-/

namespace A048545.P18096067768254503245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048546 (n + 1) - A048531 (n + 1) : ℝ))

end

end A048545.P18096067768254503245

/-!
# A048546: Smallest oblong (pronic) number containing exactly n 8's.

The programs for A048546, there is no canonical definition to state claims against.
-/

/-! ## A048546.P8632313096879426300

`A048545(n+1)+A048545(n+1)²`
-/

namespace A048546.P8632313096879426300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048545 (n + 1) + A048545 (n + 1) ^ 2

end

end A048546.P8632313096879426300

/-! ## A048546.P17723624101679563218

`(A262681(n)+A048545(n+1))*A048545(n+1)`
-/

namespace A048546.P17723624101679563218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048545 (n + 1)) * A048545 (n + 1)

end

end A048546.P17723624101679563218

/-! ## A048546.P9763536142184315493

`(A057427(n+3)+A048545(n+1))*A048545(n+1)`
-/

namespace A048546.P9763536142184315493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 (n + 3) + A048545 (n + 1)) * A048545 (n + 1)

end

end A048546.P9763536142184315493

/-! ## A048546.P4689796170467350062

`(A048545(n+1)+A000108(C(2, n+2)))*A048545(n+1)`
-/

namespace A048546.P4689796170467350062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048545 (n + 1) + A000108 (Nat.choose 2 (n + 2))) * A048545 (n + 1)

end

end A048546.P4689796170467350062

/-!
# A048547: a(n) is the smallest value of m such that A002378(m), the m-th oblong number, contains exactly n 9's.

The programs for A048547, there is no canonical definition to state claims against.
-/

/-! ## A048547.P11083529364167134949

`floor(sqrt(A048548(n+1)))`
-/

namespace A048547.P11083529364167134949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A048548 (n + 1))

end

end A048547.P11083529364167134949

/-! ## A048547.P4260731598473996963

`round(sqrt(A048548(n+1)-A000217(n)))`
-/

namespace A048547.P4260731598473996963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048548 (n + 1) - A000217 n : ℝ))

end

end A048547.P4260731598473996963

/-! ## A048547.P773418422858775686

`round(sqrt(A048548(n+1)-A002378(n)))`
-/

namespace A048547.P773418422858775686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048548 (n + 1) - A002378 n : ℝ))

end

end A048547.P773418422858775686

/-! ## A048547.P974769057404312724

`round(sqrt(A048548(n+1)-A048529(n+1)))`
-/

namespace A048547.P974769057404312724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048548 (n + 1) - A048529 (n + 1) : ℝ))

end

end A048547.P974769057404312724

/-! ## A048547.P13096255953589164198

`round(sqrt(A048548(n+1)-A048531(n+1)))`
-/

namespace A048547.P13096255953589164198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A048548 (n + 1) - A048531 (n + 1) : ℝ))

end

end A048547.P13096255953589164198

/-!
# A048548: Smallest oblong (promic) number containing exactly n 9's.

The programs for A048548, there is no canonical definition to state claims against.
-/

/-! ## A048548.P2212390512824207918

`A048547(n+1)+A048547(n+1)²`
-/

namespace A048548.P2212390512824207918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048547 (n + 1) + A048547 (n + 1) ^ 2

end

end A048548.P2212390512824207918

/-! ## A048548.P10598578073430409026

`(A262681(n)+A048547(n+1))*A048547(n+1)`
-/

namespace A048548.P10598578073430409026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A262681 n + A048547 (n + 1)) * A048547 (n + 1)

end

end A048548.P10598578073430409026

/-! ## A048548.P15920586192564585395

`(A124625(2*(n+1))+A048547(n+1))*A048547(n+1)`
-/

namespace A048548.P15920586192564585395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A124625 (2 * (n + 1)) + A048547 (n + 1)) * A048547 (n + 1)

end

end A048548.P15920586192564585395

/-! ## A048548.P17516665734481107356

`(A057427(3*(n+1))+A048547(n+1))*A048547(n+1)`
-/

namespace A048548.P17516665734481107356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 (3 * (n + 1)) + A048547 (n + 1)) * A048547 (n + 1)

end

end A048548.P17516665734481107356

/-!
# A048549: a(n+1) is next smallest prime beginning with a(n), initial prime is 2.

The programs for A048549, there is no canonical definition to state claims against.
-/

/-! ## A048549.P8244314479528167002

`A030670(A000720(a(n-1)))` with `a(0)=2`
-/

namespace A048549.P8244314479528167002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A030670 (A000720 (a (n - 1)).toNat).toNat

end

end A048549.P8244314479528167002

/-!
# A048550: a(n+1) is the next smallest prime beginning with a(n), initial prime is 3.

The programs for A048550, there is no canonical definition to state claims against.
-/

/-! ## A048550.P16584595678211407812

`A064792(A000720(a(n-1)+1))` with `a(0)=3`
-/

namespace A048550.P16584595678211407812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A064792 (A000720 (a (n - 1) + 1).toNat).toNat

end

end A048550.P16584595678211407812

/-! ## A048550.P11230429966339942224

`A236527(n+1)-A221146(A052411(2*n+3))`
-/

namespace A048550.P11230429966339942224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236527 (n + 1) - A221146 (A052411 (2 * n + 3)).toNat

end

end A048550.P11230429966339942224

/-!
# A048552: a(n+1) is next smallest prime beginning with a(n), initial prime is a(0) = 7.

The programs for A048552, there is no canonical definition to state claims against.
-/

/-! ## A048552.P3758399144701073092

`A100895(n+1)`
-/

namespace A048552.P3758399144701073092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100895 (n + 1)

end

end A048552.P3758399144701073092

/-! ## A048552.P524417426597145853

`A030670(A000720(a(n-1)))` with `a(0)=7`
-/

namespace A048552.P524417426597145853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A030670 (A000720 (a (n - 1)).toNat).toNat

end

end A048552.P524417426597145853

/-!
# A048557: a(1) = 1; a(n+1) is next smallest nontrivial square beginning with a(n).

The programs for A048557, there is no canonical definition to state claims against.
-/

/-! ## A048557.P14790107205885638439

`A048558(n)²`
-/

namespace A048557.P14790107205885638439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048558 n ^ 2

end

end A048557.P14790107205885638439

/-! ## A048557.P16640369377202499353

`A048558(n)^sqrt(A040002(n))`
-/

namespace A048557.P16640369377202499353
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048558 n : ℝ) ^ (Real.sqrt (A040002 n : ℝ))

end

end A048557.P16640369377202499353

/-! ## A048557.P3706006973430739180

`A048558(n)^p?[A048571(n)]`
-/

namespace A048557.P3706006973430739180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048571 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048558 n : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A048557.P3706006973430739180

/-! ## A048557.P6951965155362479608

`A048558(n)^A000040(A208615(n))`
-/

namespace A048557.P6951965155362479608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048558 n : ℚ) ^ (A000040 (A208615 n).toNat : ℤ)

end

end A048557.P6951965155362479608

/-!
# A048558: a(n+1)^2 is next smallest nontrivial square beginning with a(n)^2, initial square is 1.

The programs for A048558, there is no canonical definition to state claims against.
-/

/-! ## A048558.P18235868543848241172

`sqrt(A048557(n+1))`
-/

namespace A048558.P18235868543848241172
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048557 (n + 1) : ℝ)

end

end A048558.P18235868543848241172

/-! ## A048558.P17873229222087964323

`A048557(n+1)^(A208615(n)/2)`
-/

namespace A048558.P17873229222087964323
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048557 (n + 1) : ℝ) ^ ((A208615 n : ℚ) / 2 : ℝ)

end

end A048558.P17873229222087964323

/-!
# A048559: a(n+1) is next smallest nontrivial square beginning with a(n), initial square is 4.

The programs for A048559, there is no canonical definition to state claims against.
-/

/-! ## A048559.P16714221269053204576

`A048560(n)²`
-/

namespace A048559.P16714221269053204576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048560 n ^ 2

end

end A048559.P16714221269053204576

/-! ## A048559.P11923045295577832179

`A048560(n)^p?[A048571(n)]`
-/

namespace A048559.P11923045295577832179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048571 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048560 n : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A048559.P11923045295577832179

/-! ## A048559.P496357963501432322

`A048560(n)^A000040(A208615(n))`
-/

namespace A048559.P496357963501432322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048560 n : ℚ) ^ (A000040 (A208615 n).toNat : ℤ)

end

end A048559.P496357963501432322

/-!
# A048560: a(n+1)^2 is next smallest nontrivial square beginning with a(n)^2, initial square is 4.

The programs for A048560, there is no canonical definition to state claims against.
-/

/-! ## A048560.P10402214894949666841

`sqrt(A048559(n))`
-/

namespace A048560.P10402214894949666841
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048559 n : ℝ)

end

end A048560.P10402214894949666841

/-! ## A048560.P384513801683398439

`A048559(n)^(A208615(n)/2)`
-/

namespace A048560.P384513801683398439
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048559 n : ℝ) ^ ((A208615 n : ℚ) / 2 : ℝ)

end

end A048560.P384513801683398439

/-!
# A048561: a(n+1) is next smallest nontrivial square beginning with a(n), initial square is 9.

The programs for A048561, there is no canonical definition to state claims against.
-/

/-! ## A048561.P10454789180270468444

`A048562(n)²`
-/

namespace A048561.P10454789180270468444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048562 n ^ 2

end

end A048561.P10454789180270468444

/-!
# A048562: a(n+1)^2 is next smallest nontrivial square beginning with a(n)^2, initial square is 9.

The programs for A048562, there is no canonical definition to state claims against.
-/

/-! ## A048562.P2864205392406881416

`sqrt(A048561(n))`
-/

namespace A048562.P2864205392406881416
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048561 n : ℝ)

end

end A048562.P2864205392406881416

/-! ## A048562.P9982448902258499621

`A048561(n)^(A208615(n)/2)`
-/

namespace A048562.P9982448902258499621
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048561 n : ℝ) ^ ((A208615 n : ℚ) / 2 : ℝ)

end

end A048562.P9982448902258499621

/-!
# A048563: a(n+1) is next smallest nontrivial cube beginning with a(n), initial cube is 1.

The programs for A048563, there is no canonical definition to state claims against.
-/

/-! ## A048563.P13952479303838981811

`A048564(n)^3`
-/

namespace A048563.P13952479303838981811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048564 n ^ 3

end

end A048563.P13952479303838981811

/-!
# A048569: Values of k for which the number of divisors of the central binomial coefficient C(k, floor(k/2)) exceeds the number of divisors of all other binomial coefficients C(k,j).

The programs for A048569, there is no canonical definition to state claims against.
-/

/-! ## A048569.P16062806865176895685

`eq[0, A048485(1+n)]+1`
-/

namespace A048569.P16062806865176895685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048485 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048569.P16062806865176895685

/-! ## A048569.P10250089873431636571

`lt[A048485(n+1), 1]+1`
-/

namespace A048569.P10250089873431636571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048485 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A048569.P10250089873431636571

/-! ## A048569.P17761250053440174314

`eq[A048475(n+1), A110654(n)]+1`
-/

namespace A048569.P17761250053440174314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A048569.P17761250053440174314

/-! ## A048569.P15405291425402010515

`record[gcd(n+1, A048485(A000027(n+1)))]`
-/

namespace A048569.P15405291425402010515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A048485 (A000027 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P15405291425402010515

/-! ## A048569.P11923841008911330900

`record[gcd(1-A001489(n), A048485(n+1))]`
-/

namespace A048569.P11923841008911330900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A001489 n) (A048485 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P11923841008911330900

/-! ## A048569.P17410357744717777769

`eq[A004526(n+1), A048475(n+1)]+1`
-/

namespace A048569.P17410357744717777769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048475 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A048569.P17410357744717777769

/-! ## A048569.P17736709860977265474

`record[(n+1)*A117980(A048485(n+1)²)]`
-/

namespace A048569.P17736709860977265474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A117980 (A048485 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P17736709860977265474

/-! ## A048569.P3449777557770046565

`record[xor(-A048485(n+1), A000027(n+1))]`
-/

namespace A048569.P3449777557770046565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-A048485 (n + 1)) (A000027 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P3449777557770046565

/-! ## A048569.P17317976046177302761

`record[(n+1)/A000005(A048485(n+1)+1)]`
-/

namespace A048569.P17317976046177302761
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000005 (A048485 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P17317976046177302761

/-! ## A048569.P12372143760772614027

`record[(n+1)/A000203(A048485(n+1)+1)]`
-/

namespace A048569.P12372143760772614027
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000203 (A048485 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P12372143760772614027

/-! ## A048569.P12744109217423270091

`record[(n+1)*A117980(A048485(n+1)^2)]`
-/

namespace A048569.P12744109217423270091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A117980 (A048485 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048569.P12744109217423270091

/-! ## A048569.P3655760203365861370

`lt[A048485(1-(n^a(A001221(n))-n)), 1]` with `a(0)=1`
-/

namespace A048569.P3655760203365861370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A048485 (SequenceMachineLib.roundAway (1 - ((n : ℚ) ^ (f1 (A001221 n).toNat : ℤ) - (n : ℚ)))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A048569.P3655760203365861370

/-!
# A048570: Triangle T(n,k) = number of divisors of binomial(n,k).

The programs for A048570, the canonical program `A048570.P17125824842376526747` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048570 has offset 0).

The definition of A048570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048570.P17125824842376526747

`A000005(A007318(n))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A048570

/-- `A000005(A007318(n))` -/
def P17125824842376526747.Spec : Prop :=
  ∀ n, P17125824842376526747.a n = A048570 n

theorem P17125824842376526747.correct : P17125824842376526747.Spec := by
  intro n
  simp only [A048570]

end A048570

/-! ## A048570.P16374365915753267624

`∏{e}[T(n-1,k)+T(n-1,k-1), #+1]` with `a(0)=1`
-/

namespace A048570.P16374365915753267624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A048570.P16374365915753267624

namespace A048570

/-- `∏{e}[T(n-1,k)+T(n-1,k-1), #+1]` -/
def P16374365915753267624.Spec : Prop :=
  ∀ n, (P16374365915753267624.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P16896192122749992419

`∑{d}[T(n-1,k-1)+T(n-1,k), ceil(1/#)]` with `a(0)=1`
-/

namespace A048570.P16896192122749992419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈1 / (d : ℚ)⌉

end

end A048570.P16896192122749992419

namespace A048570

/-- `∑{d}[T(n-1,k-1)+T(n-1,k), ceil(1/#)]` -/
def P16896192122749992419.Spec : Prop :=
  ∀ n, P16896192122749992419.a n = A048570 n

end A048570

/-! ## A048570.P2168498713571171447

`∏{e}[C(row(n), col(n)), #+1]`
-/

namespace A048570.P2168498713571171447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A048570.P2168498713571171447

namespace A048570

/-- `∏{e}[C(row(n), col(n)), #+1]` -/
def P2168498713571171447.Spec : Prop :=
  ∀ n, (P2168498713571171447.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P17538492555603263988

`∑{d}[C(row(n), col(n)), ((-1)^#)²]`
-/

namespace A048570.P17538492555603263988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((-1) ^ d) ^ 2

end

end A048570.P17538492555603263988

namespace A048570

/-- `∑{d}[C(row(n), col(n)), ((-1)^#)²]` -/
def P17538492555603263988.Spec : Prop :=
  ∀ n, P17538492555603263988.a n = A048570 n

end A048570

/-! ## A048570.P12991665516064147145

`∏{e}[A007318(n), #+1]`
-/

namespace A048570.P12991665516064147145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P12991665516064147145

namespace A048570

/-- `∏{e}[A007318(n), #+1]` -/
def P12991665516064147145.Spec : Prop :=
  ∀ n, (P12991665516064147145.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P13497028517495051385

`∏{e}[A117440(n), #+1]`
-/

namespace A048570.P13497028517495051385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117440 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P13497028517495051385

namespace A048570

/-- `∏{e}[A117440(n), #+1]` -/
def P13497028517495051385.Spec : Prop :=
  ∀ n, (P13497028517495051385.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P226567825627177544

`∏{e}[A130595(n), #+1]`
-/

namespace A048570.P226567825627177544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P226567825627177544

namespace A048570

/-- `∏{e}[A130595(n), #+1]` -/
def P226567825627177544.Spec : Prop :=
  ∀ n, (P226567825627177544.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P3143448757571927360

`∏{e}[Δ[A102363(n)], #+1]`
-/

namespace A048570.P3143448757571927360
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P3143448757571927360

namespace A048570

/-- `∏{e}[Δ[A102363(n)], #+1]` -/
def P3143448757571927360.Spec : Prop :=
  ∀ n, (P3143448757571927360.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P15416897018206001671

`∏{e}[A014473(n)+1, #+1]`
-/

namespace A048570.P15416897018206001671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P15416897018206001671

namespace A048570

/-- `∏{e}[A014473(n)+1, #+1]` -/
def P15416897018206001671.Spec : Prop :=
  ∀ n, (P15416897018206001671.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P15737370982530852532

`∏{e}[A028326(n)/2, #+1]`
-/

namespace A048570.P15737370982530852532
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p + 1)

end

end A048570.P15737370982530852532

namespace A048570

/-- `∏{e}[A028326(n)/2, #+1]` -/
def P15737370982530852532.Spec : Prop :=
  ∀ n, (P15737370982530852532.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P11929477190336170541

`∏{e}[ceil(A134059(n)/3), #+1]`
-/

namespace A048570.P11929477190336170541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P11929477190336170541

namespace A048570

/-- `∏{e}[ceil(A134059(n)/3), #+1]` -/
def P11929477190336170541.Spec : Prop :=
  ∀ n, (P11929477190336170541.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P9936018028498032048

`∏{e}[ceil(A134060(n)/3), #+1]`
-/

namespace A048570.P9936018028498032048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134060 n : ℚ) / 3⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P9936018028498032048

namespace A048570

/-- `∏{e}[ceil(A134060(n)/3), #+1]` -/
def P9936018028498032048.Spec : Prop :=
  ∀ n, (P9936018028498032048.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P6203345124197505811

`∏{e}[ceil(A135087(n)/4), #+1]`
-/

namespace A048570.P6203345124197505811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135087 n : ℚ) / 4⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P6203345124197505811

namespace A048570

/-- `∏{e}[ceil(A135087(n)/4), #+1]` -/
def P6203345124197505811.Spec : Prop :=
  ∀ n, (P6203345124197505811.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P16872328238290703513

`∏{e}[round(A135089(n)/5), #+1]`
-/

namespace A048570.P16872328238290703513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A135089 n : ℚ) / 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A048570.P16872328238290703513

namespace A048570

/-- `∏{e}[round(A135089(n)/5), #+1]` -/
def P16872328238290703513.Spec : Prop :=
  ∀ n, (P16872328238290703513.a n : ℤ) = A048570 n

end A048570

/-! ## A048570.P17382176998333293266

`∑{d}[A007318(n), A007318(val(#, 3))]`
-/

namespace A048570.P17382176998333293266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007318 (SequenceMachineLib.valuation d 3)

end

end A048570.P17382176998333293266

namespace A048570

/-- `∑{d}[A007318(n), A007318(val(#, 3))]` -/
def P17382176998333293266.Spec : Prop :=
  ∀ n, P17382176998333293266.a n = A048570 n

end A048570

/-! ## A048570.P1946585680729765310

`∑{d}[A007318(n), A000009(C(2, #))]`
-/

namespace A048570.P1946585680729765310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000009 (Nat.choose 2 d)

end

end A048570.P1946585680729765310

namespace A048570

/-- `∑{d}[A007318(n), A000009(C(2, #))]` -/
def P1946585680729765310.Spec : Prop :=
  ∀ n, P1946585680729765310.a n = A048570 n

end A048570

/-! ## A048570.P4690903149886365666

`∑{d}[A007318(n), A007318(C(2, #))]`
-/

namespace A048570.P4690903149886365666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007318 (Nat.choose 2 d)

end

end A048570.P4690903149886365666

namespace A048570

/-- `∑{d}[A007318(n), A007318(C(2, #))]` -/
def P4690903149886365666.Spec : Prop :=
  ∀ n, P4690903149886365666.a n = A048570 n

end A048570

/-! ## A048570.P11495500298156104797

`∑{d}[A007318(n), A007318(floor(1/#))]`
-/

namespace A048570.P11495500298156104797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007318 ⌊1 / (d : ℚ)⌋.toNat

end

end A048570.P11495500298156104797

namespace A048570

/-- `∑{d}[A007318(n), A007318(floor(1/#))]` -/
def P11495500298156104797.Spec : Prop :=
  ∀ n, P11495500298156104797.a n = A048570 n

end A048570

/-! ## A048570.P11613274056451362655

`A320111(A124927(n))`
-/

namespace A048570.P11613274056451362655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (A124927 n).toNat

end

end A048570.P11613274056451362655

namespace A048570

/-- `A320111(A124927(n))` -/
def P11613274056451362655.Spec : Prop :=
  ∀ n, P11613274056451362655.a n = A048570 n

end A048570

/-!
# A048571: Triangle read by rows: T(n,k) = number of distinct prime factors of C(n,k).

The programs for A048571, the canonical program `A048571.P4485784298280140691` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048571 has offset 0).

The definition of A048571 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048571.P4485784298280140691

`A001221(A007318(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A048571

/-- `A001221(A007318(n))` -/
def P4485784298280140691.Spec : Prop :=
  ∀ n, P4485784298280140691.a n = A048571 n

theorem P4485784298280140691.correct : P4485784298280140691.Spec := by
  intro n
  simp only [A048571]

end A048571

/-! ## A048571.P3158796717790291512

`log2(A103444(n))`
-/

namespace A048571.P3158796717790291512
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A103444 n : ℝ)

end

end A048571.P3158796717790291512

namespace A048571

/-- `log2(A103444(n))` -/
def P3158796717790291512.Spec : Prop :=
  ∀ n, P3158796717790291512.a n = (A048571 n : ℝ)

end A048571

/-! ## A048571.P6199113320778421276

`A048105(2*A103444(n))`
-/

namespace A048571.P6199113320778421276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (2 * A103444 n).toNat

end

end A048571.P6199113320778421276

namespace A048571

/-- `A048105(2*A103444(n))` -/
def P6199113320778421276.Spec : Prop :=
  ∀ n, P6199113320778421276.a n = A048571 n

end A048571

/-! ## A048571.P5868524264583844603

`A383160(A103444(n)²)`
-/

namespace A048571.P5868524264583844603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383160 (A103444 n ^ 2).toNat

end

end A048571.P5868524264583844603

namespace A048571

/-- `A383160(A103444(n)²)` -/
def P5868524264583844603.Spec : Prop :=
  ∀ n, P5868524264583844603.a n = A048571 n

end A048571

/-! ## A048571.P6502428535954991284

`∑{e}[∏{p}[T(n-1,k)+T(n-1,k-1), #], #]` with `a(0)=1`
-/

namespace A048571.P6502428535954991284
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A048571.P6502428535954991284

namespace A048571

/-- `∑{e}[∏{p}[T(n-1,k)+T(n-1,k-1), #], #]` -/
def P6502428535954991284.Spec : Prop :=
  ∀ n, (P6502428535954991284.a n : ℤ) = A048571 n

end A048571

/-! ## A048571.P12300458815749248824

`∑{e}[A080396(n), #]`
-/

namespace A048571.P12300458815749248824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080396 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A048571.P12300458815749248824

namespace A048571

/-- `∑{e}[A080396(n), #]` -/
def P12300458815749248824.Spec : Prop :=
  ∀ n, (P12300458815749248824.a n : ℤ) = A048571 n

end A048571

/-! ## A048571.P2781281260685658964

`∑{p}[A007318(n), C(#, #)]`
-/

namespace A048571.P2781281260685658964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose p p

end

end A048571.P2781281260685658964

namespace A048571

/-- `∑{p}[A007318(n), C(#, #)]` -/
def P2781281260685658964.Spec : Prop :=
  ∀ n, (P2781281260685658964.a n : ℤ) = A048571 n

end A048571

/-! ## A048571.P17991297671069870944

`∑{p}[T(n-1,k)-T(n-1,k-1), A033676(#)]` with `a(0)=1`
-/

namespace A048571.P17991297671069870944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A033676 p

end

end A048571.P17991297671069870944

namespace A048571

/-- `∑{p}[T(n-1,k)-T(n-1,k-1), A033676(#)]` -/
def P17991297671069870944.Spec : Prop :=
  ∀ n, P17991297671069870944.a n = A048571 n

end A048571

/-! ## A048571.P8965096236327245428

`∑{p}[T(n-1,k)-T(n-1,k-1), A097325(#)]` with `a(0)=1`
-/

namespace A048571.P8965096236327245428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A097325 p

end

end A048571.P8965096236327245428

namespace A048571

/-- `∑{p}[T(n-1,k)-T(n-1,k-1), A097325(#)]` -/
def P8965096236327245428.Spec : Prop :=
  ∀ n, P8965096236327245428.a n = A048571 n

end A048571

/-! ## A048571.P15262107528989083741

`∑{e}[T(n-1,k-1)+T(n-1,k), A016042(#)]` with `a(0)=1`
-/

namespace A048571.P15262107528989083741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A016042 (Nat.factorization (f1 n) p)

end

end A048571.P15262107528989083741

namespace A048571

/-- `∑{e}[T(n-1,k-1)+T(n-1,k), A016042(#)]` -/
def P15262107528989083741.Spec : Prop :=
  ∀ n, P15262107528989083741.a n = A048571 n

end A048571

/-! ## A048571.P15705877767881590564

`∑{p}[A007318(n), A001222(#)]`
-/

namespace A048571.P15705877767881590564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A048571.P15705877767881590564

namespace A048571

/-- `∑{p}[A007318(n), A001222(#)]` -/
def P15705877767881590564.Spec : Prop :=
  ∀ n, P15705877767881590564.a n = A048571 n

end A048571

/-! ## A048571.P8479859409407585656

`∑{p}[A007318(n), A010051(#)]`
-/

namespace A048571.P8479859409407585656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A010051 p

end

end A048571.P8479859409407585656

namespace A048571

/-- `∑{p}[A007318(n), A010051(#)]` -/
def P8479859409407585656.Spec : Prop :=
  ∀ n, P8479859409407585656.a n = A048571 n

end A048571

/-! ## A048571.P17629809947111575343

`∑{p}[A007318(n), A014306(#)]`
-/

namespace A048571.P17629809947111575343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A014306 p

end

end A048571.P17629809947111575343

namespace A048571

/-- `∑{p}[A007318(n), A014306(#)]` -/
def P17629809947111575343.Spec : Prop :=
  ∀ n, P17629809947111575343.a n = A048571 n

end A048571

/-! ## A048571.P2797223348549834286

`∑{p}[A007318(n), A032741(#)]`
-/

namespace A048571.P2797223348549834286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A032741 p

end

end A048571.P2797223348549834286

namespace A048571

/-- `∑{p}[A007318(n), A032741(#)]` -/
def P2797223348549834286.Spec : Prop :=
  ∀ n, P2797223348549834286.a n = A048571 n

end A048571

/-! ## A048571.P17540250239589680317

`∑{p}[A007318(n), A033676(#)]`
-/

namespace A048571.P17540250239589680317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A033676 p

end

end A048571.P17540250239589680317

namespace A048571

/-- `∑{p}[A007318(n), A033676(#)]` -/
def P17540250239589680317.Spec : Prop :=
  ∀ n, P17540250239589680317.a n = A048571 n

end A048571

/-! ## A048571.P919179061054112501

`∑{e}[A007318(n), A005709(#)]`
-/

namespace A048571.P919179061054112501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A005709 (Nat.factorization (f1 n).natAbs p)

end

end A048571.P919179061054112501

namespace A048571

/-- `∑{e}[A007318(n), A005709(#)]` -/
def P919179061054112501.Spec : Prop :=
  ∀ n, P919179061054112501.a n = A048571 n

end A048571

/-! ## A048571.P3583080474003595281

`∑{e}[A007318(n), A036064(#)]`
-/

namespace A048571.P3583080474003595281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A036064 (Nat.factorization (f1 n).natAbs p)

end

end A048571.P3583080474003595281

namespace A048571

/-- `∑{e}[A007318(n), A036064(#)]` -/
def P3583080474003595281.Spec : Prop :=
  ∀ n, P3583080474003595281.a n = A048571 n

end A048571

/-! ## A048571.P823363322193326385

`∑{e}[A007318(n), A069010(#)]`
-/

namespace A048571.P823363322193326385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A069010 (Nat.factorization (f1 n).natAbs p)

end

end A048571.P823363322193326385

namespace A048571

/-- `∑{e}[A007318(n), A069010(#)]` -/
def P823363322193326385.Spec : Prop :=
  ∀ n, P823363322193326385.a n = A048571 n

end A048571

/-! ## A048571.P6641336784441423194

`∑{e}[A007318(n), A156254(#)]`
-/

namespace A048571.P6641336784441423194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A156254 (Nat.factorization (f1 n).natAbs p)

end

end A048571.P6641336784441423194

namespace A048571

/-- `∑{e}[A007318(n), A156254(#)]` -/
def P6641336784441423194.Spec : Prop :=
  ∀ n, P6641336784441423194.a n = A048571 n

end A048571

/-! ## A048571.P4336830698487372044

`A061395(A278218(n))`
-/

namespace A048571.P4336830698487372044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A278218 n).toNat

end

end A048571.P4336830698487372044

namespace A048571

/-- `A061395(A278218(n))` -/
def P4336830698487372044.Spec : Prop :=
  ∀ n, P4336830698487372044.a n = A048571 n

end A048571

/-!
# A048572: a(n) = sum of digits of a(n-1)*a(n-2).

The programs for A048572, the canonical program `A048572.P13017132504727043006` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048572 has offset 1).

The definition of A048572 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048572.P13017132504727043006

`A007953(a(n-1)*a(n-2))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A048572

/-- `A007953(a(n-1)*a(n-2))` -/
def P13017132504727043006.Spec : Prop :=
  ∀ n, P13017132504727043006.a n = A048572 (n + 1)

theorem P13017132504727043006.correct : P13017132504727043006.Spec := by
  intro n
  simp only [A048572, Nat.add_sub_cancel]

end A048572

/-!
# A048573: a(n) = a(n-1) + 2*a(n-2), a(0)=2, a(1)=3.

The programs for A048573, the canonical program `A048573.P2715505086605759479` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048573 has offset 0).

The definition of A048573 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*a(n-2)` (program `A048573.P2715505086605759479`, by `A048573.P2715505086605759479.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048573.P423545671374754340

`ogf((2+x)/(1-x-2x^2))`
-/

namespace A048573.P423545671374754340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -1, -2] n

end

end A048573.P423545671374754340

namespace A048573

/-- `ogf((2+x)/(1-x-2x^2))` -/
def P423545671374754340.Spec : Prop :=
  ∀ n, P423545671374754340.a n = A048573 n

/-- Found by the tactic `generating_function`. -/
theorem P423545671374754340.correct : P423545671374754340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048573, Nat.add_sub_cancel, A048573.P423545671374754340.a, A048573.P2715505086605759479.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048573

/-! ## A048573.P2715505086605759479

`a(n-1)+2*a(n-2)` with `a(0)=2, a(1)=3`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048573

/-- `a(n-1)+2*a(n-2)` -/
def P2715505086605759479.Spec : Prop :=
  ∀ n, (P2715505086605759479.a n : ℤ) = A048573 n

theorem P2715505086605759479.correct : P2715505086605759479.Spec := by
  intro n
  simp only [A048573]

end A048573

/-! ## A048573.P17114924418843750408

`A084170(n)+1`
-/

namespace A048573.P17114924418843750408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084170 n + 1

end

end A048573.P17114924418843750408

namespace A048573

/-- `A084170(n)+1` -/
def P17114924418843750408.Spec : Prop :=
  ∀ n, P17114924418843750408.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17114924418843750408.correct : P17114924418843750408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P17114924418843750408.a, A048573.P2715505086605759479.a] [A084170, A084170.P3384186663672245564.a]

end A048573

/-! ## A048573.P860745771624273405

`abs(A083581(n)-3)`
-/

namespace A048573.P860745771624273405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A083581 n - 3|

end

end A048573.P860745771624273405

namespace A048573

/-- `abs(A083581(n)-3)` -/
def P860745771624273405.Spec : Prop :=
  ∀ n, P860745771624273405.a n = A048573 n

end A048573

/-! ## A048573.P7564937113790240136

`2^n+A001045(n+1)`
-/

namespace A048573.P7564937113790240136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + A001045 (n + 1)

end

end A048573.P7564937113790240136

namespace A048573

/-- `2^n+A001045(n+1)` -/
def P7564937113790240136.Spec : Prop :=
  ∀ n, P7564937113790240136.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7564937113790240136.correct : P7564937113790240136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P7564937113790240136.a, A048573.P2715505086605759479.a] [A001045, A001045.P7867134490160464591.a]

end A048573

/-! ## A048573.P16476294408334774848

`A130755(n)-A166249(n)`
-/

namespace A048573.P16476294408334774848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130755 n - A166249 n

end

end A048573.P16476294408334774848

namespace A048573

/-- `A130755(n)-A166249(n)` -/
def P16476294408334774848.Spec : Prop :=
  ∀ n, P16476294408334774848.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16476294408334774848.correct : P16476294408334774848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P16476294408334774848.a, A048573.P2715505086605759479.a] [A130755, A130755.P8640777015960531994.a, A166249, A166249.P2064107582142863584.a, A128834, A128834.P4430347604004376390.a]

end A048573

/-! ## A048573.P5198332211518086188

`A083322(n+1)+A024493(n)`
-/

namespace A048573.P5198332211518086188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083322 (n + 1) + A024493 n

end

end A048573.P5198332211518086188

namespace A048573

/-- `A083322(n+1)+A024493(n)` -/
def P5198332211518086188.Spec : Prop :=
  ∀ n, P5198332211518086188.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5198332211518086188.correct : P5198332211518086188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P5198332211518086188.a, A048573.P2715505086605759479.a] [A024493, A024493.P11628047555256374901.a, A083322, A083322.P814296045214432664.a, A081374, A081374.P9606731641529379562.a]

end A048573

/-! ## A048573.P5815519869009552350

`A007679(n+1)+A139763(n)`
-/

namespace A048573.P5815519869009552350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007679 (n + 1) + A139763 n

end

end A048573.P5815519869009552350

namespace A048573

/-- `A007679(n+1)+A139763(n)` -/
def P5815519869009552350.Spec : Prop :=
  ∀ n, P5815519869009552350.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5815519869009552350.correct : P5815519869009552350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P5815519869009552350.a, A048573.P2715505086605759479.a] [A007679, A007679.P14526759962440073437.a, A139763, A139763.P13311849933044043768.a]

end A048573

/-! ## A048573.P12836197224144041484

`A001045(n+2)+A078008(n)`
-/

namespace A048573.P12836197224144041484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 2) + A078008 n

end

end A048573.P12836197224144041484

namespace A048573

/-- `A001045(n+2)+A078008(n)` -/
def P12836197224144041484.Spec : Prop :=
  ∀ n, P12836197224144041484.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12836197224144041484.correct : P12836197224144041484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P12836197224144041484.a, A048573.P2715505086605759479.a] [A001045, A001045.P7867134490160464591.a, A078008, A078008.P1209086084566211837.a]

end A048573

/-! ## A048573.P14700067162333980149

`A062510(n+1)-A078008(n)`
-/

namespace A048573.P14700067162333980149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062510 (n + 1) - A078008 n

end

end A048573.P14700067162333980149

namespace A048573

/-- `A062510(n+1)-A078008(n)` -/
def P14700067162333980149.Spec : Prop :=
  ∀ n, P14700067162333980149.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14700067162333980149.correct : P14700067162333980149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P14700067162333980149.a, A048573.P2715505086605759479.a] [A062510, A062510.P5158205566425357391.a, A078008, A078008.P1209086084566211837.a]

end A048573

/-! ## A048573.P4047883625357723942

`A014551(n)+2*A001045(n)`
-/

namespace A048573.P4047883625357723942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014551 n + 2 * A001045 n

end

end A048573.P4047883625357723942

namespace A048573

/-- `A014551(n)+2*A001045(n)` -/
def P4047883625357723942.Spec : Prop :=
  ∀ n, P4047883625357723942.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4047883625357723942.correct : P4047883625357723942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P4047883625357723942.a, A048573.P2715505086605759479.a] [A001045, A001045.P7867134490160464591.a, A014551, A014551.P15201545406723710920.a]

end A048573

/-! ## A048573.P2187252137204223629

`abs(A140360(n+1))-A280560(n+1)`
-/

namespace A048573.P2187252137204223629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A140360 (n + 1)| - A280560 (n + 1)

end

end A048573.P2187252137204223629

namespace A048573

/-- `abs(A140360(n+1))-A280560(n+1)` -/
def P2187252137204223629.Spec : Prop :=
  ∀ n, P2187252137204223629.a n = A048573 n

end A048573

/-! ## A048573.P15546258153204490158

`A112387(2*n)+A112387(2*n+1)`
-/

namespace A048573.P15546258153204490158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112387 (2 * n) + A112387 (2 * n + 1)

end

end A048573.P15546258153204490158

namespace A048573

/-- `A112387(2*n)+A112387(2*n+1)` -/
def P15546258153204490158.Spec : Prop :=
  ∀ n, P15546258153204490158.a n = A048573 n

end A048573

/-! ## A048573.P297916193393813231

`A135318(2*n)+A135318(2*n+1)`
-/

namespace A048573.P297916193393813231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135318 (2 * n) + A135318 (2 * n + 1)

end

end A048573.P297916193393813231

namespace A048573

/-- `A135318(2*n)+A135318(2*n+1)` -/
def P297916193393813231.Spec : Prop :=
  ∀ n, P297916193393813231.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P297916193393813231.correct : P297916193393813231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P297916193393813231.a, A048573.P2715505086605759479.a] [A135318, A135318.P10650517794508722738.a]

end A048573

/-! ## A048573.P17823199148482044788

`A084214(n+2)/2`
-/

namespace A048573.P17823199148482044788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084214 (n + 2) : ℚ) / 2

end

end A048573.P17823199148482044788

namespace A048573

/-- `A084214(n+2)/2` -/
def P17823199148482044788.Spec : Prop :=
  ∀ n, P17823199148482044788.a n = (A048573 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17823199148482044788.correct : P17823199148482044788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P17823199148482044788.a, A048573.P2715505086605759479.a] [A084214, A084214.P17183988949145241867.a]

end A048573

/-! ## A048573.P211835311589008472

`A290604(n)+A083944(n)`
-/

namespace A048573.P211835311589008472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290604 n + A083944 n

end

end A048573.P211835311589008472

namespace A048573

/-- `A290604(n)+A083944(n)` -/
def P211835311589008472.Spec : Prop :=
  ∀ n, P211835311589008472.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P211835311589008472.correct : P211835311589008472.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P211835311589008472.a, A048573.P2715505086605759479.a] [A083944, A083944.P8877717128862183118.a, A290604, A290604.P6094117073178759081.a]

end A048573

/-! ## A048573.P5453007707638786360

`A001045(n+3)-A000079(n)`
-/

namespace A048573.P5453007707638786360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 3) - A000079 n

end

end A048573.P5453007707638786360

namespace A048573

/-- `A001045(n+3)-A000079(n)` -/
def P5453007707638786360.Spec : Prop :=
  ∀ n, P5453007707638786360.a n = A048573 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5453007707638786360.correct : P5453007707638786360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P5453007707638786360.a, A048573.P2715505086605759479.a] [A000079, A000079.P10855139691139572931.a, A001045, A001045.P7867134490160464591.a]

end A048573

/-! ## A048573.P5233065608667397287

`A081254(n+2)-A081254(n+1)`
-/

namespace A048573.P5233065608667397287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081254 (n + 2) - A081254 (n + 1)

end

end A048573.P5233065608667397287

namespace A048573

/-- `A081254(n+2)-A081254(n+1)` -/
def P5233065608667397287.Spec : Prop :=
  ∀ n, P5233065608667397287.a n = A048573 n

end A048573

/-! ## A048573.P17540130000339540488

`(A001045(n+2)+A062510(n+1))/2`
-/

namespace A048573.P17540130000339540488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001045 (n + 2) + A062510 (n + 1) : ℚ) / 2

end

end A048573.P17540130000339540488

namespace A048573

/-- `(A001045(n+2)+A062510(n+1))/2` -/
def P17540130000339540488.Spec : Prop :=
  ∀ n, P17540130000339540488.a n = (A048573 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17540130000339540488.correct : P17540130000339540488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048573] [A048573.P17540130000339540488.a, A048573.P2715505086605759479.a] [A001045, A001045.P7867134490160464591.a, A062510, A062510.P5158205566425357391.a]

end A048573

/-! ## A048573.P14866103464004582639

`(5*2^n+(-1)^n)/3`
-/

namespace A048573.P14866103464004582639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 2 ^ n : ℤ) + (-1) ^ n : ℚ) / 3

end

end A048573.P14866103464004582639

namespace A048573

/-- `(5*2^n+(-1)^n)/3` -/
def P14866103464004582639.Spec : Prop :=
  ∀ n, P14866103464004582639.a n = (A048573 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14866103464004582639.correct : P14866103464004582639.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048573, Nat.add_sub_cancel, A048573.P14866103464004582639.a, A048573.P2715505086605759479.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048573, Nat.add_sub_cancel, A048573.P14866103464004582639.a, A048573.P2715505086605759479.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048573

/-!
# A048574: Self-convolution of 1 2 3 5 7 11 15 22 30 42 56 77 ... (A000041).

The programs for A048574, there is no canonical definition to state claims against.
-/

/-! ## A048574.P854277817182525288

`A000712(n+2)-2*A000041(n+2)`
-/

namespace A048574.P854277817182525288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 (n + 2) - 2 * A000041 (n + 2)

end

end A048574.P854277817182525288

/-! ## A048574.P13581564131835829221

`A052837(2+n)`
-/

namespace A048574.P13581564131835829221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052837 (2 + n)

end

end A048574.P13581564131835829221

/-! ## A048574.P3052935335636962579

`record[A052837(abs(2-n))]`
-/

namespace A048574.P3052935335636962579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052837 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048574.P3052935335636962579

/-! ## A048574.P7972226999016401948

`record[or(A000007(n), A052837(n))]`
-/

namespace A048574.P7972226999016401948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 n) (A052837 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048574.P7972226999016401948

/-! ## A048574.P2680652327572695626

`record[abs(A000041(n)-A122768(n))]`
-/

namespace A048574.P2680652327572695626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000041 n - A122768 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048574.P2680652327572695626

/-! ## A048574.P6886841232006707931

`A122768(n+2)-A000041(n+2)`
-/

namespace A048574.P6886841232006707931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122768 (n + 2) - A000041 (n + 2)

end

end A048574.P6886841232006707931

/-! ## A048574.P18338634366926009045

`A000712(n+2)-A139582(n+2)`
-/

namespace A048574.P18338634366926009045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 (n + 2) - A139582 (n + 2)

end

end A048574.P18338634366926009045

/-! ## A048574.P5215026128960950179

`A060642(∑[n+1]+2)`
-/

namespace A048574.P5215026128960950179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060642 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A048574.P5215026128960950179

/-!
# A048575: Pisot sequences L(2,5), E(2,5).

The programs for A048575, the canonical program `A048575.P12938457523830492032` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048575 has offset 0).

The definition of A048575 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048575.P11993439838456127076

`ogf((2-x)/(1-3x+x^2))`
-/

namespace A048575.P11993439838456127076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1] [1, -3, 1] n

end

end A048575.P11993439838456127076

namespace A048575

/-- `ogf((2-x)/(1-3x+x^2))` -/
def P11993439838456127076.Spec : Prop :=
  ∀ n, P11993439838456127076.a n = A048575 n

/-- Found by the tactic `generating_function`. -/
theorem P11993439838456127076.correct : P11993439838456127076.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048575, Nat.add_sub_cancel, A048575.P11993439838456127076.a, A048575.P12938457523830492032.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048575

/-! ## A048575.P12938457523830492032

`3*a(n-1)-a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048575

/-- `3*a(n-1)-a(n-2)` -/
def P12938457523830492032.Spec : Prop :=
  ∀ n, P12938457523830492032.a n = A048575 n

theorem P12938457523830492032.correct : P12938457523830492032.Spec := by
  intro n
  simp only [A048575]

end A048575

/-! ## A048575.P14989904225379299726

`A000045(2*n+3)`
-/

namespace A048575.P14989904225379299726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 3)

end

end A048575.P14989904225379299726

namespace A048575

/-- `A000045(2*n+3)` -/
def P14989904225379299726.Spec : Prop :=
  ∀ n, P14989904225379299726.a n = A048575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14989904225379299726.correct : P14989904225379299726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048575] [A048575.P14989904225379299726.a, A048575.P12938457523830492032.a] [A000045, A000045.P11838749114346432762.a]

end A048575

/-! ## A048575.P6439175069291055621

`2*A001906(n+1)-A001906(n)`
-/

namespace A048575.P6439175069291055621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001906 (n + 1) - A001906 n

end

end A048575.P6439175069291055621

namespace A048575

/-- `2*A001906(n+1)-A001906(n)` -/
def P6439175069291055621.Spec : Prop :=
  ∀ n, P6439175069291055621.a n = A048575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6439175069291055621.correct : P6439175069291055621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048575] [A048575.P6439175069291055621.a, A048575.P12938457523830492032.a] [A001906, A001906.P15149022156944616941.a]

end A048575

/-! ## A048575.P16639559101546863722

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=2, a(1)=5`
-/

namespace A048575.P16639559101546863722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  ⌊(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ) + (1 : ℚ) / 2⌋

end

end A048575.P16639559101546863722

namespace A048575

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P16639559101546863722.Spec : Prop :=
  ∀ n, P16639559101546863722.a n = A048575 n

end A048575

/-! ## A048575.P17012197809086486979

`Δ[ogf(1/(1-3x+x^2))]`
-/

namespace A048575.P17012197809086486979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048575.P17012197809086486979

namespace A048575

/-- `Δ[ogf(1/(1-3x+x^2))]` -/
def P17012197809086486979.Spec : Prop :=
  ∀ n, P17012197809086486979.a n = A048575 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17012197809086486979.correct : P17012197809086486979.Spec := by
  sequence_tactic Tactics.keepers_merged [A048575] [A048575.P17012197809086486979.f1, A048575.P17012197809086486979.a, A048575.P12938457523830492032.a] []

end A048575

/-! ## A048575.P8728624157492085393

`floor(ϕ²*a(n-1))` with `a(0)=2`
-/

namespace A048575.P8728624157492085393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋

end

end A048575.P8728624157492085393

namespace A048575

/-- `floor(ϕ²*a(n-1))` -/
def P8728624157492085393.Spec : Prop :=
  ∀ n, P8728624157492085393.a n = A048575 n

end A048575

/-! ## A048575.P7405609602143145053

`round(ϕ²*a(n-1))` with `a(0)=2`
-/

namespace A048575.P7405609602143145053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A048575.P7405609602143145053

namespace A048575

/-- `round(ϕ²*a(n-1))` -/
def P7405609602143145053.Spec : Prop :=
  ∀ n, P7405609602143145053.a n = A048575 n

end A048575

/-! ## A048575.P14105400246333232879

`round(a(n-1)/(2-ϕ))` with `a(0)=2`
-/

namespace A048575.P14105400246333232879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (2 - Real.goldenRatio))

end

end A048575.P14105400246333232879

namespace A048575

/-- `round(a(n-1)/(2-ϕ))` -/
def P14105400246333232879.Spec : Prop :=
  ∀ n, P14105400246333232879.a n = A048575 n

end A048575

/-! ## A048575.P10818477479090942480

`floor(ϕ*ϕ*a(n-1))` with `a(0)=2`
-/

namespace A048575.P10818477479090942480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ))⌋

end

end A048575.P10818477479090942480

namespace A048575

/-- `floor(ϕ*ϕ*a(n-1))` -/
def P10818477479090942480.Spec : Prop :=
  ∀ n, P10818477479090942480.a n = A048575 n

end A048575

/-! ## A048575.P6815011205136930370

`round(ϕ*ϕ*a(n-1))` with `a(0)=2`
-/

namespace A048575.P6815011205136930370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ)))

end

end A048575.P6815011205136930370

namespace A048575

/-- `round(ϕ*ϕ*a(n-1))` -/
def P6815011205136930370.Spec : Prop :=
  ∀ n, P6815011205136930370.a n = A048575 n

end A048575

/-! ## A048575.P4229109429578722274

`-ceil(-(ϕ²*a(n-1)))` with `a(0)=2`
-/

namespace A048575.P4229109429578722274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  -⌈-(Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))⌉

end

end A048575.P4229109429578722274

namespace A048575

/-- `-ceil(-(ϕ²*a(n-1)))` -/
def P4229109429578722274.Spec : Prop :=
  ∀ n, P4229109429578722274.a n = A048575 n

end A048575

/-! ## A048575.P13174230848288889016

`record[a(n-2)-a(n-1)]` with `a(0)=2, a(1)=1`
-/

namespace A048575.P13174230848288889016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048575.P13174230848288889016

namespace A048575

/-- `record[a(n-2)-a(n-1)]` -/
def P13174230848288889016.Spec : Prop :=
  ∀ n, P13174230848288889016.a n = A048575 n

end A048575

/-! ## A048575.P17966645377050383762

`lcm(3, a(n-1))-a(n-2)` with `a(0)=2, a(1)=5`
-/

namespace A048575.P17966645377050383762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - a (n - 2)

end

end A048575.P17966645377050383762

namespace A048575

/-- `lcm(3, a(n-1))-a(n-2)` -/
def P17966645377050383762.Spec : Prop :=
  ∀ n, P17966645377050383762.a n = A048575 n

end A048575

/-! ## A048575.P13513627910374824532

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=2, a(1)=5`
-/

namespace A048575.P13513627910374824532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A048575.P13513627910374824532

namespace A048575

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P13513627910374824532.Spec : Prop :=
  ∀ n, P13513627910374824532.a n = A048575 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13513627910374824532.correct : P13513627910374824532.Spec := by
  intro n
  simp only [A048575, Nat.add_sub_cancel, A048575.P13513627910374824532.a, A048575.P12938457523830492032.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048575

/-! ## A048575.P6318671188702382004

`a(n-1)-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=2, a(1)=5`
-/

namespace A048575.P6318671188702382004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A048575.P6318671188702382004

namespace A048575

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1))` -/
def P6318671188702382004.Spec : Prop :=
  ∀ n, P6318671188702382004.a n = A048575 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6318671188702382004.correct : P6318671188702382004.Spec := by
  intro n
  simp only [A048575, Nat.add_sub_cancel, A048575.P6318671188702382004.a, A048575.P12938457523830492032.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048575

/-! ## A048575.P10502065462389468896

`Δ[A035508(n)]`
-/

namespace A048575.P10502065462389468896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035508 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048575.P10502065462389468896

namespace A048575

/-- `Δ[A035508(n)]` -/
def P10502065462389468896.Spec : Prop :=
  ∀ n, P10502065462389468896.a n = A048575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10502065462389468896.correct : P10502065462389468896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048575] [A048575.P10502065462389468896.f1, A048575.P10502065462389468896.a, A048575.P12938457523830492032.a] [A035508, A035508.P9420847389558792345.a, A000045, A000045.P11838749114346432762.a]

end A048575

/-! ## A048575.P14221976031355464296

`A122367(n+1)`
-/

namespace A048575.P14221976031355464296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 (n + 1)

end

end A048575.P14221976031355464296

namespace A048575

/-- `A122367(n+1)` -/
def P14221976031355464296.Spec : Prop :=
  ∀ n, P14221976031355464296.a n = A048575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14221976031355464296.correct : P14221976031355464296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048575] [A048575.P14221976031355464296.a, A048575.P12938457523830492032.a] [A122367, A122367.P7867433205098725434.a]

end A048575

/-! ## A048575.P12121659132963830138

`A001519(n+2)`
-/

namespace A048575.P12121659132963830138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (n + 2)

end

end A048575.P12121659132963830138

namespace A048575

/-- `A001519(n+2)` -/
def P12121659132963830138.Spec : Prop :=
  ∀ n, P12121659132963830138.a n = A048575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12121659132963830138.correct : P12121659132963830138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048575] [A048575.P12121659132963830138.a, A048575.P12938457523830492032.a] [A001519, A001519.P3024448327137573148.a]

end A048575

/-! ## A048575.P9310311134717693300

`A020695(2*n)`
-/

namespace A048575.P9310311134717693300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (2 * n)

end

end A048575.P9310311134717693300

namespace A048575

/-- `A020695(2*n)` -/
def P9310311134717693300.Spec : Prop :=
  ∀ n, P9310311134717693300.a n = A048575 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9310311134717693300.correct : P9310311134717693300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048575] [A048575.P9310311134717693300.a, A048575.P12938457523830492032.a] [A020695, A020695.P5292720263086745780.a]

end A048575

/-!
# A048576: Pisot sequence L(2,7).

The programs for A048576, the canonical program `A048576.P14674218448893603417` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048576 has offset 0).

The definition of A048576 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048576.P14674218448893603417

`ceil(a(n-1)²/a(n-2))` with `a(0)=2, a(1)=7`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048576

/-- `ceil(a(n-1)²/a(n-2))` -/
def P14674218448893603417.Spec : Prop :=
  ∀ n, P14674218448893603417.a n = A048576 n

theorem P14674218448893603417.correct : P14674218448893603417.Spec := by
  intro n
  simp only [A048576]

end A048576

/-! ## A048576.P11037166351314632197

`ceil(a(n-1)/a(n-2)*a(n-1))` with `a(0)=2, a(1)=7`
-/

namespace A048576.P11037166351314632197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  ⌈(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌉

end

end A048576.P11037166351314632197

namespace A048576

/-- `ceil(a(n-1)/a(n-2)*a(n-1))` -/
def P11037166351314632197.Spec : Prop :=
  ∀ n, P11037166351314632197.a n = A048576 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11037166351314632197.correct : P11037166351314632197.Spec := by
  intro n
  simp only [A048576, Nat.add_sub_cancel, A048576.P11037166351314632197.a, A048576.P14674218448893603417.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048576

/-! ## A048576.P346541461440943421

`ceil(a(n-1)^2/a(n-2))` with `a(0)=2, a(1)=7`
-/

namespace A048576.P346541461440943421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048576.P346541461440943421

namespace A048576

/-- `ceil(a(n-1)^2/a(n-2))` -/
def P346541461440943421.Spec : Prop :=
  ∀ n, P346541461440943421.a n = A048576 n

/-- Found by the tactic `unfold`. -/
theorem P346541461440943421.correct : P346541461440943421.Spec := by
  intro n
  simp only [A048576, Nat.add_sub_cancel, A048576.P346541461440943421.a, A048576.P14674218448893603417.a, SequenceMachineLib.memo_apply]

end A048576

/-! ## A048576.P15265397798697174701

`floor((a(n-1)²-1)/a(n-2))+1` with `a(0)=2, a(1)=7`
-/

namespace A048576.P15265397798697174701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  ⌊(a (n - 1) ^ 2 - 1 : ℚ) / (a (n - 2) : ℚ)⌋ + 1

end

end A048576.P15265397798697174701

namespace A048576

/-- `floor((a(n-1)²-1)/a(n-2))+1` -/
def P15265397798697174701.Spec : Prop :=
  ∀ n, P15265397798697174701.a n = A048576 n

end A048576

/-!
# A048577: Pisot sequence L(3,4).

The programs for A048577, the canonical program `A048577.P13834030148595370685` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048577 has offset 0).

The definition of A048577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048577.P16103363779859135144

`ogf((3-2x-2x^2)/(1-2x+x^3))`
-/

namespace A048577.P16103363779859135144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2, -2] [1, -2, 0, 1] n

end

end A048577.P16103363779859135144

namespace A048577

/-- `ogf((3-2x-2x^2)/(1-2x+x^3))` -/
def P16103363779859135144.Spec : Prop :=
  ∀ n, P16103363779859135144.a n = A048577 n

/-- Found by the tactic `generating_function`. -/
theorem P16103363779859135144.correct : P16103363779859135144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048577, Nat.add_sub_cancel, A048577.P16103363779859135144.a, A048577.P13834030148595370685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048577

/-! ## A048577.P17058707086128218911

`A000045(n+3)+1`
-/

namespace A048577.P17058707086128218911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 1

end

end A048577.P17058707086128218911

namespace A048577

/-- `A000045(n+3)+1` -/
def P17058707086128218911.Spec : Prop :=
  ∀ n, P17058707086128218911.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17058707086128218911.correct : P17058707086128218911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P17058707086128218911.a, A048577.P13834030148595370685.a] [A000045, A000045.P11838749114346432762.a]

end A048577

/-! ## A048577.P13834030148595370685

`2*a(n-1)-a(n-3)` with `a(0)=3, a(1)=4, a(2)=6`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048577

/-- `2*a(n-1)-a(n-3)` -/
def P13834030148595370685.Spec : Prop :=
  ∀ n, P13834030148595370685.a n = A048577 n

theorem P13834030148595370685.correct : P13834030148595370685.Spec := by
  intro n
  simp only [A048577]

end A048577

/-! ## A048577.P14009066345478752064

`floor(ϕ*a(n-1))` with `a(0)=3`
-/

namespace A048577.P14009066345478752064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊Real.goldenRatio * (a (n - 1) : ℝ)⌋

end

end A048577.P14009066345478752064

namespace A048577

/-- `floor(ϕ*a(n-1))` -/
def P14009066345478752064.Spec : Prop :=
  ∀ n, P14009066345478752064.a n = A048577 n

end A048577

/-! ## A048577.P4746094440535450258

`∑[ogf((-3+2x+2x^2)/(-1+x+x^2))]`
-/

namespace A048577.P4746094440535450258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2, -2] [1, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048577.P4746094440535450258

namespace A048577

/-- `∑[ogf((-3+2x+2x^2)/(-1+x+x^2))]` -/
def P4746094440535450258.Spec : Prop :=
  ∀ n, P4746094440535450258.a n = A048577 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4746094440535450258.correct : P4746094440535450258.Spec := by
  sequence_tactic Tactics.keepers_merged [A048577] [A048577.P4746094440535450258.f1, A048577.P4746094440535450258.a, A048577.P13834030148595370685.a] []

end A048577

/-! ## A048577.P1375961206572766142

`ceil(ϕ*a(n-1))-1` with `a(0)=3`
-/

namespace A048577.P1375961206572766142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌈Real.goldenRatio * (a (n - 1) : ℝ)⌉ - 1

end

end A048577.P1375961206572766142

namespace A048577

/-- `ceil(ϕ*a(n-1))-1` -/
def P1375961206572766142.Spec : Prop :=
  ∀ n, P1375961206572766142.a n = A048577 n

end A048577

/-! ## A048577.P17969215692575638117

`floor(a(n-1)/(ϕ-1))` with `a(0)=3`
-/

namespace A048577.P17969215692575638117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(a (n - 1) : ℝ) / (Real.goldenRatio - 1)⌋

end

end A048577.P17969215692575638117

namespace A048577

/-- `floor(a(n-1)/(ϕ-1))` -/
def P17969215692575638117.Spec : Prop :=
  ∀ n, P17969215692575638117.a n = A048577 n

end A048577

/-! ## A048577.P3772416161729614401

`-ceil(a(n-1)/(1-ϕ))` with `a(0)=3`
-/

namespace A048577.P3772416161729614401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  -⌈(a (n - 1) : ℝ) / (1 - Real.goldenRatio)⌉

end

end A048577.P3772416161729614401

namespace A048577

/-- `-ceil(a(n-1)/(1-ϕ))` -/
def P3772416161729614401.Spec : Prop :=
  ∀ n, P3772416161729614401.a n = A048577 n

end A048577

/-! ## A048577.P1415999597678156294

`round(ϕ*a(n-1))-1` with `a(0)=3, a(1)=4, a(2)=6`
-/

namespace A048577.P1415999597678156294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4, 6] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) - 1

end

end A048577.P1415999597678156294

namespace A048577

/-- `round(ϕ*a(n-1))-1` -/
def P1415999597678156294.Spec : Prop :=
  ∀ n, P1415999597678156294.a n = A048577 n

end A048577

/-! ## A048577.P4095594948357259810

`a(n-1)+a(n-2)-1` with `a(0)=3, a(1)=4`
-/

namespace A048577.P4095594948357259810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n a =>
  a (n - 1) + (a (n - 2) - 1)

end

end A048577.P4095594948357259810

namespace A048577

/-- `a(n-1)+a(n-2)-1` -/
def P4095594948357259810.Spec : Prop :=
  ∀ n, P4095594948357259810.a n = A048577 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4095594948357259810.correct : P4095594948357259810.Spec := by
  sequence_tactic Tactics.keepers_merged [A048577] [A048577.P4095594948357259810.a, A048577.P13834030148595370685.a] []

end A048577

/-! ## A048577.P13887289774038362756

`a(n-1)-(1-a(n-2))` with `a(0)=3, a(1)=4`
-/

namespace A048577.P13887289774038362756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n a =>
  a (n - 1) - (1 - a (n - 2))

end

end A048577.P13887289774038362756

namespace A048577

/-- `a(n-1)-(1-a(n-2))` -/
def P13887289774038362756.Spec : Prop :=
  ∀ n, P13887289774038362756.a n = A048577 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13887289774038362756.correct : P13887289774038362756.Spec := by
  sequence_tactic Tactics.keepers_merged [A048577] [A048577.P13887289774038362756.a, A048577.P13834030148595370685.a] []

end A048577

/-! ## A048577.P8139328142185382835

`A020695(n)+1`
-/

namespace A048577.P8139328142185382835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n + 1

end

end A048577.P8139328142185382835

namespace A048577

/-- `A020695(n)+1` -/
def P8139328142185382835.Spec : Prop :=
  ∀ n, P8139328142185382835.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8139328142185382835.correct : P8139328142185382835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P8139328142185382835.a, A048577.P13834030148595370685.a] [A020695, A020695.P5292720263086745780.a]

end A048577

/-! ## A048577.P5490724347004913390

`A018910(n)-1`
-/

namespace A048577.P5490724347004913390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018910 n - 1

end

end A048577.P5490724347004913390

namespace A048577

/-- `A018910(n)-1` -/
def P5490724347004913390.Spec : Prop :=
  ∀ n, P5490724347004913390.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5490724347004913390.correct : P5490724347004913390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P5490724347004913390.a, A048577.P13834030148595370685.a] [A018910, A018910.P6801859677616987351.a]

end A048577

/-! ## A048577.P17905404923663931739

`A001611(n+3)`
-/

namespace A048577.P17905404923663931739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 3)

end

end A048577.P17905404923663931739

namespace A048577

/-- `A001611(n+3)` -/
def P17905404923663931739.Spec : Prop :=
  ∀ n, P17905404923663931739.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17905404923663931739.correct : P17905404923663931739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P17905404923663931739.a, A048577.P13834030148595370685.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A048577

/-! ## A048577.P4578997401991187728

`A001911(n)+3`
-/

namespace A048577.P4578997401991187728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n + 3

end

end A048577.P4578997401991187728

namespace A048577

/-- `A001911(n)+3` -/
def P4578997401991187728.Spec : Prop :=
  ∀ n, P4578997401991187728.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4578997401991187728.correct : P4578997401991187728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P4578997401991187728.a, A048577.P13834030148595370685.a] [A001911, A001911.P2299546665043418976.a, A000045, A000045.P11838749114346432762.a]

end A048577

/-! ## A048577.P2948798802244367525

`record[A226649(n+3)]`
-/

namespace A048577.P2948798802244367525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226649 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048577.P2948798802244367525

namespace A048577

/-- `record[A226649(n+3)]` -/
def P2948798802244367525.Spec : Prop :=
  ∀ n, P2948798802244367525.a n = A048577 n

end A048577

/-! ## A048577.P14543122370980644078

`A169622(n+1)-2`
-/

namespace A048577.P14543122370980644078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169622 (n + 1) - 2

end

end A048577.P14543122370980644078

namespace A048577

/-- `A169622(n+1)-2` -/
def P14543122370980644078.Spec : Prop :=
  ∀ n, P14543122370980644078.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14543122370980644078.correct : P14543122370980644078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P14543122370980644078.a, A048577.P13834030148595370685.a] [A169622, A169622.P3758201145390346648.a, A000045, A000045.P11838749114346432762.a]

end A048577

/-! ## A048577.P8747249373445161947

`A000071(n+3)+2`
-/

namespace A048577.P8747249373445161947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) + 2

end

end A048577.P8747249373445161947

namespace A048577

/-- `A000071(n+3)+2` -/
def P8747249373445161947.Spec : Prop :=
  ∀ n, P8747249373445161947.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8747249373445161947.correct : P8747249373445161947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P8747249373445161947.a, A048577.P13834030148595370685.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A048577

/-! ## A048577.P1401704319413582501

`A157725(n+3)-1`
-/

namespace A048577.P1401704319413582501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157725 (n + 3) - 1

end

end A048577.P1401704319413582501

namespace A048577

/-- `A157725(n+3)-1` -/
def P1401704319413582501.Spec : Prop :=
  ∀ n, P1401704319413582501.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1401704319413582501.correct : P1401704319413582501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P1401704319413582501.a, A048577.P13834030148595370685.a] [A157725, A157725.P13486500630838488650.a, A000045, A000045.P11838749114346432762.a]

end A048577

/-! ## A048577.P5066854556405223884

`A157726(n+3)-2`
-/

namespace A048577.P5066854556405223884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157726 (n + 3) - 2

end

end A048577.P5066854556405223884

namespace A048577

/-- `A157726(n+3)-2` -/
def P5066854556405223884.Spec : Prop :=
  ∀ n, P5066854556405223884.a n = A048577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5066854556405223884.correct : P5066854556405223884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048577] [A048577.P5066854556405223884.a, A048577.P13834030148595370685.a] [A157726, A157726.P7037374530455403318.a, A000045, A000045.P11838749114346432762.a]

end A048577

/-!
# A048578: Pisot sequence L(3,5).

The programs for A048578, the canonical program `A048578.P13686089786535013419` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048578 has offset 0).

The definition of A048578 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048578.P13686089786535013419

`2^(n+1)+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048578

/-- `2^(n+1)+1` -/
def P13686089786535013419.Spec : Prop :=
  ∀ n, (P13686089786535013419.a n : ℤ) = A048578 n

theorem P13686089786535013419.correct : P13686089786535013419.Spec := by
  intro n
  simp only [A048578]

end A048578

/-! ## A048578.P4312210482861414760

`ogf((3-4x)/(1-3x+2x^2))`
-/

namespace A048578.P4312210482861414760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4] [1, -3, 2] n

end

end A048578.P4312210482861414760

namespace A048578

/-- `ogf((3-4x)/(1-3x+2x^2))` -/
def P4312210482861414760.Spec : Prop :=
  ∀ n, P4312210482861414760.a n = A048578 n

/-- Found by the tactic `generating_function`. -/
theorem P4312210482861414760.correct : P4312210482861414760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048578, Nat.add_sub_cancel, A048578.P4312210482861414760.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048578

/-! ## A048578.P15517524501352306659

`3*a(n-1)-2*a(n-2)` with `a(0)=3, a(1)=5`
-/

namespace A048578.P15517524501352306659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 5] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A048578.P15517524501352306659

namespace A048578

/-- `3*a(n-1)-2*a(n-2)` -/
def P15517524501352306659.Spec : Prop :=
  ∀ n, P15517524501352306659.a n = A048578 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15517524501352306659.correct : P15517524501352306659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048578, Nat.add_sub_cancel, A048578.P15517524501352306659.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048578, Nat.add_sub_cancel, A048578.P15517524501352306659.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048578

/-! ## A048578.P10340454836774406538

`or(1, 2*2^n)`
-/

namespace A048578.P10340454836774406538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * 2 ^ n)

end

end A048578.P10340454836774406538

namespace A048578

/-- `or(1, 2*2^n)` -/
def P10340454836774406538.Spec : Prop :=
  ∀ n, (P10340454836774406538.a n : ℤ) = A048578 n

end A048578

/-! ## A048578.P12331370830908354800

`xor(1, 2*2^n)`
-/

namespace A048578.P12331370830908354800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * 2 ^ n)

end

end A048578.P12331370830908354800

namespace A048578

/-- `xor(1, 2*2^n)` -/
def P12331370830908354800.Spec : Prop :=
  ∀ n, (P12331370830908354800.a n : ℤ) = A048578 n

end A048578

/-! ## A048578.P1711623699321051567

`∑[gcd(2, T(n-1,k+1))^n]` with `a(0)=3`
-/

namespace A048578.P1711623699321051567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  Nat.gcd 2 (SequenceMachineLib.triUpRight f1 n) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048578.P1711623699321051567

namespace A048578

/-- `∑[gcd(2, T(n-1,k+1))^n]` -/
def P1711623699321051567.Spec : Prop :=
  ∀ n, (P1711623699321051567.a n : ℤ) = A048578 n

end A048578

/-! ## A048578.P128327938421935212

`∑{#}[2, #^n*#]`
-/

namespace A048578.P128327938421935212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), k ^ n * k

end

end A048578.P128327938421935212

namespace A048578

/-- `∑{#}[2, #^n*#]` -/
def P128327938421935212.Spec : Prop :=
  ∀ n, (P128327938421935212.a n : ℤ) = A048578 n

/-- Found by the tactic `keepers_merged`. -/
theorem P128327938421935212.correct : P128327938421935212.Spec := by
  sequence_tactic Tactics.keepers_merged [A048578] [A048578.P128327938421935212.f1, A048578.P128327938421935212.a, A048578.P13686089786535013419.a] []

end A048578

/-! ## A048578.P2256916653010868802

`∑[abs(Δ[xor(1, 2^n)])]`
-/

namespace A048578.P2256916653010868802
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 ^ n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048578.P2256916653010868802

namespace A048578

/-- `∑[abs(Δ[xor(1, 2^n)])]` -/
def P2256916653010868802.Spec : Prop :=
  ∀ n, P2256916653010868802.a n = A048578 n

end A048578

/-! ## A048578.P5634315348467146246

`2*a(n-1)-1` with `a(0)=3`
-/

namespace A048578.P5634315348467146246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  2 * a (n - 1) - 1

end

end A048578.P5634315348467146246

namespace A048578

/-- `2*a(n-1)-1` -/
def P5634315348467146246.Spec : Prop :=
  ∀ n, P5634315348467146246.a n = A048578 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5634315348467146246.correct : P5634315348467146246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048578, Nat.add_sub_cancel, A048578.P5634315348467146246.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048578, Nat.add_sub_cancel, A048578.P5634315348467146246.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048578

/-! ## A048578.P2864821244578991639

`lcm(2, a(n-1))-1` with `a(0)=3`
-/

namespace A048578.P2864821244578991639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  (Int.lcm 2 (a (n - 1)) : ℤ) - 1

end

end A048578.P2864821244578991639

namespace A048578

/-- `lcm(2, a(n-1))-1` -/
def P2864821244578991639.Spec : Prop :=
  ∀ n, P2864821244578991639.a n = A048578 n

end A048578

/-! ## A048578.P6342718905410390130

`∑[a(((-1)^n)²)^n]` with `a(0)=3, a(1)=2`
-/

namespace A048578.P6342718905410390130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 2] fun n f1 =>
  f1 (((-1) ^ n) ^ 2).toNat ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048578.P6342718905410390130

namespace A048578

/-- `∑[a(((-1)^n)²)^n]` -/
def P6342718905410390130.Spec : Prop :=
  ∀ n, (P6342718905410390130.a n : ℤ) = A048578 n

end A048578

/-! ## A048578.P17163072321372994249

`a(n-1)+a(n-1)-1` with `a(0)=3`
-/

namespace A048578.P17163072321372994249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + a (n - 1) - 1

end

end A048578.P17163072321372994249

namespace A048578

/-- `a(n-1)+a(n-1)-1` -/
def P17163072321372994249.Spec : Prop :=
  ∀ n, P17163072321372994249.a n = A048578 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17163072321372994249.correct : P17163072321372994249.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048578, Nat.add_sub_cancel, A048578.P17163072321372994249.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048578, Nat.add_sub_cancel, A048578.P17163072321372994249.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048578

/-! ## A048578.P1321960053471059613

`a(n-1)/(1-1/2)-1` with `a(0)=3`
-/

namespace A048578.P1321960053471059613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) / (1 - (1 : ℚ) / 2) - 1

end

end A048578.P1321960053471059613

namespace A048578

/-- `a(n-1)/(1-1/2)-1` -/
def P1321960053471059613.Spec : Prop :=
  ∀ n, P1321960053471059613.a n = (A048578 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1321960053471059613.correct : P1321960053471059613.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048578, Nat.add_sub_cancel, A048578.P1321960053471059613.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048578, Nat.add_sub_cancel, A048578.P1321960053471059613.a, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048578

/-! ## A048578.P10107980902778765726

`abs(1-a(n-1)-a(n-1))` with `a(0)=3`
-/

namespace A048578.P10107980902778765726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  |1 - a (n - 1) - a (n - 1)|

end

end A048578.P10107980902778765726

namespace A048578

/-- `abs(1-a(n-1)-a(n-1))` -/
def P10107980902778765726.Spec : Prop :=
  ∀ n, P10107980902778765726.a n = A048578 n

end A048578

/-! ## A048578.P14384641524522318114

`1-xor(2-a(n-1), a(n-1))` with `a(0)=3`
-/

namespace A048578.P14384641524522318114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  1 - Int.xor (2 - a (n - 1)) (a (n - 1))

end

end A048578.P14384641524522318114

namespace A048578

/-- `1-xor(2-a(n-1), a(n-1))` -/
def P14384641524522318114.Spec : Prop :=
  ∀ n, P14384641524522318114.a n = A048578 n

end A048578

/-! ## A048578.P6071146132332729015

`A000051(n+1)`
-/

namespace A048578.P6071146132332729015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 1)

end

end A048578.P6071146132332729015

namespace A048578

/-- `A000051(n+1)` -/
def P6071146132332729015.Spec : Prop :=
  ∀ n, P6071146132332729015.a n = A048578 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6071146132332729015.correct : P6071146132332729015.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048578] [A048578.P6071146132332729015.a, A048578.P13686089786535013419.a] []

end A048578

/-!
# A048579: Pisot sequence L(3,8).

The programs for A048579, the canonical program `A048579.P15262648230355956899` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048579 has offset 0).

The definition of A048579 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048579.P15262648230355956899

`ceil(a(n-1)²/a(n-2))` with `a(0)=3, a(1)=8`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048579

/-- `ceil(a(n-1)²/a(n-2))` -/
def P15262648230355956899.Spec : Prop :=
  ∀ n, P15262648230355956899.a n = A048579 n

theorem P15262648230355956899.correct : P15262648230355956899.Spec := by
  intro n
  simp only [A048579]

end A048579

/-! ## A048579.P3611523482171499828

`ceil(a(n-1)/a(n-2)*a(n-1))` with `a(0)=3, a(1)=8`
-/

namespace A048579.P3611523482171499828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  ⌈(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌉

end

end A048579.P3611523482171499828

namespace A048579

/-- `ceil(a(n-1)/a(n-2)*a(n-1))` -/
def P3611523482171499828.Spec : Prop :=
  ∀ n, P3611523482171499828.a n = A048579 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3611523482171499828.correct : P3611523482171499828.Spec := by
  intro n
  simp only [A048579, Nat.add_sub_cancel, A048579.P3611523482171499828.a, A048579.P15262648230355956899.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048579

/-! ## A048579.P10765083040021715056

`floor(a(n-1)/a(n-2)*a(n-1))+1` with `a(0)=3, a(1)=8`
-/

namespace A048579.P10765083040021715056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  ⌊(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌋ + 1

end

end A048579.P10765083040021715056

namespace A048579

/-- `floor(a(n-1)/a(n-2)*a(n-1))+1` -/
def P10765083040021715056.Spec : Prop :=
  ∀ n, P10765083040021715056.a n = A048579 n

end A048579

/-! ## A048579.P6121086184129644666

`ceil(a(n-1)^2/a(n-2))` with `a(0)=3, a(1)=8`
-/

namespace A048579.P6121086184129644666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048579.P6121086184129644666

namespace A048579

/-- `ceil(a(n-1)^2/a(n-2))` -/
def P6121086184129644666.Spec : Prop :=
  ∀ n, P6121086184129644666.a n = A048579 n

/-- Found by the tactic `unfold`. -/
theorem P6121086184129644666.correct : P6121086184129644666.Spec := by
  intro n
  simp only [A048579, Nat.add_sub_cancel, A048579.P6121086184129644666.a, A048579.P15262648230355956899.a, SequenceMachineLib.memo_apply]

end A048579

/-! ## A048579.P10518204088599577206

`floor(a(n-1)²/a(n-2))+1` with `a(0)=3, a(1)=8`
-/

namespace A048579.P10518204088599577206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  ⌊(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌋ + 1

end

end A048579.P10518204088599577206

namespace A048579

/-- `floor(a(n-1)²/a(n-2))+1` -/
def P10518204088599577206.Spec : Prop :=
  ∀ n, P10518204088599577206.a n = A048579 n

end A048579

/-!
# A048580: Pisot sequence L(3,10).

The programs for A048580, the canonical program `A048580.P9275668782280333019` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048580 has offset 0).

The definition of A048580 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048580.P9275668782280333019

`4*a(n-1)-2*a(n-2)` with `a(0)=3, a(1)=10`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048580

/-- `4*a(n-1)-2*a(n-2)` -/
def P9275668782280333019.Spec : Prop :=
  ∀ n, P9275668782280333019.a n = A048580 n

theorem P9275668782280333019.correct : P9275668782280333019.Spec := by
  intro n
  simp only [A048580]

end A048580

/-! ## A048580.P7525660913206268895

`ceil(a(n-1)²/a(n-2))` with `a(0)=3, a(1)=10`
-/

namespace A048580.P7525660913206268895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 10] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048580.P7525660913206268895

namespace A048580

/-- `ceil(a(n-1)²/a(n-2))` -/
def P7525660913206268895.Spec : Prop :=
  ∀ n, P7525660913206268895.a n = A048580 n

end A048580

/-! ## A048580.P12185459884622303676

`ogf((3-2x)/(1-4x+2x^2))`
-/

namespace A048580.P12185459884622303676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2] [1, -4, 2] n

end

end A048580.P12185459884622303676

namespace A048580

/-- `ogf((3-2x)/(1-4x+2x^2))` -/
def P12185459884622303676.Spec : Prop :=
  ∀ n, P12185459884622303676.a n = A048580 n

/-- Found by the tactic `generating_function`. -/
theorem P12185459884622303676.correct : P12185459884622303676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048580, Nat.add_sub_cancel, A048580.P12185459884622303676.a, A048580.P9275668782280333019.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048580

/-! ## A048580.P8062605511834779481

`Δ[ogf(1/(1-4x+2x^2))]`
-/

namespace A048580.P8062605511834779481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P8062605511834779481

namespace A048580

/-- `Δ[ogf(1/(1-4x+2x^2))]` -/
def P8062605511834779481.Spec : Prop :=
  ∀ n, P8062605511834779481.a n = A048580 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8062605511834779481.correct : P8062605511834779481.Spec := by
  sequence_tactic Tactics.keepers_merged [A048580] [A048580.P8062605511834779481.f1, A048580.P8062605511834779481.a, A048580.P9275668782280333019.a] []

end A048580

/-! ## A048580.P5446432308693318877

`record[floor(T(n-1,k)*(2+sqrt(2)))]` with `a(0)=3`
-/

namespace A048580.P5446432308693318877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  ⌊((SequenceMachineLib.triUp f1 n : ℤ) : ℝ) * (2 + Real.sqrt (2 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048580.P5446432308693318877

namespace A048580

/-- `record[floor(T(n-1,k)*(2+sqrt(2)))]` -/
def P5446432308693318877.Spec : Prop :=
  ∀ n, P5446432308693318877.a n = A048580 n

end A048580

/-! ## A048580.P12459542520276039061

`floor((2+sqrt(2))*a(n-1))` with `a(0)=3`
-/

namespace A048580.P12459542520276039061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(2 + Real.sqrt (2 : ℝ)) * (a (n - 1) : ℝ)⌋

end

end A048580.P12459542520276039061

namespace A048580

/-- `floor((2+sqrt(2))*a(n-1))` -/
def P12459542520276039061.Spec : Prop :=
  ∀ n, P12459542520276039061.a n = A048580 n

end A048580

/-! ## A048580.P8980757722459836387

`round((sqrt(2)+2)*a(n-1))` with `a(0)=3`
-/

namespace A048580.P8980757722459836387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (2 : ℝ) + 2) * (a (n - 1) : ℝ))

end

end A048580.P8980757722459836387

namespace A048580

/-- `round((sqrt(2)+2)*a(n-1))` -/
def P8980757722459836387.Spec : Prop :=
  ∀ n, P8980757722459836387.a n = A048580 n

end A048580

/-! ## A048580.P10944118885908903800

`Δ[ceil((sqrt(2)+2)*a(n-1))]` with `a(0)=1`
-/

namespace A048580.P10944118885908903800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌈(Real.sqrt (2 : ℝ) + 2) * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P10944118885908903800

namespace A048580

/-- `Δ[ceil((sqrt(2)+2)*a(n-1))]` -/
def P10944118885908903800.Spec : Prop :=
  ∀ n, P10944118885908903800.a n = A048580 n

end A048580

/-! ## A048580.P8368579407109448232

`floor(2*a(n-1)/(2-sqrt(2)))` with `a(0)=3`
-/

namespace A048580.P8368579407109448232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(2 * a (n - 1) : ℝ) / (2 - Real.sqrt (2 : ℝ))⌋

end

end A048580.P8368579407109448232

namespace A048580

/-- `floor(2*a(n-1)/(2-sqrt(2)))` -/
def P8368579407109448232.Spec : Prop :=
  ∀ n, P8368579407109448232.a n = A048580 n

end A048580

/-! ## A048580.P14179350663287955710

`∑[ceil((sqrt(2)+2)*a(n-1))]` with `a(0)=3, a(1)=7`
-/

namespace A048580.P14179350663287955710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 7] fun n f1 =>
  ⌈(Real.sqrt (2 : ℝ) + 2) * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048580.P14179350663287955710

namespace A048580

/-- `∑[ceil((sqrt(2)+2)*a(n-1))]` -/
def P14179350663287955710.Spec : Prop :=
  ∀ n, P14179350663287955710.a n = A048580 n

end A048580

/-! ## A048580.P10600545452168956068

`(3/2-sqrt(2))*(2-sqrt(2))^n+(3/2+sqrt(2))*(2+sqrt(2))^n`
-/

namespace A048580.P10600545452168956068
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((3 : ℚ) / 2 : ℝ) - Real.sqrt (2 : ℝ)) * (2 - Real.sqrt (2 : ℝ)) ^ n + (((3 : ℚ) / 2 : ℝ) + Real.sqrt (2 : ℝ)) * (2 + Real.sqrt (2 : ℝ)) ^ n

end

end A048580.P10600545452168956068

namespace A048580

/-- `(3/2-sqrt(2))*(2-sqrt(2))^n+(3/2+sqrt(2))*(2+sqrt(2))^n` -/
def P10600545452168956068.Spec : Prop :=
  ∀ n, P10600545452168956068.a n = (A048580 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10600545452168956068.correct : P10600545452168956068.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048580, Nat.add_sub_cancel, A048580.P10600545452168956068.a, A048580.P9275668782280333019.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048580, Nat.add_sub_cancel, A048580.P10600545452168956068.a, A048580.P9275668782280333019.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A048580

/-! ## A048580.P3650188039934794754

`Δ[A007070(n)]`
-/

namespace A048580.P3650188039934794754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P3650188039934794754

namespace A048580

/-- `Δ[A007070(n)]` -/
def P3650188039934794754.Spec : Prop :=
  ∀ n, P3650188039934794754.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3650188039934794754.correct : P3650188039934794754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P3650188039934794754.f1, A048580.P3650188039934794754.a, A048580.P9275668782280333019.a] [A007070, A007070.P13442380677436507997.a]

end A048580

/-! ## A048580.P1088854522616331873

`A007052(1+n)`
-/

namespace A048580.P1088854522616331873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007052 (1 + n)

end

end A048580.P1088854522616331873

namespace A048580

/-- `A007052(1+n)` -/
def P1088854522616331873.Spec : Prop :=
  ∀ n, P1088854522616331873.a n = A048580 n

end A048580

/-! ## A048580.P718743138727127163

`Δ[Δ[A006012(n)]]`
-/

namespace A048580.P718743138727127163
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006012 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P718743138727127163

namespace A048580

/-- `Δ[Δ[A006012(n)]]` -/
def P718743138727127163.Spec : Prop :=
  ∀ n, P718743138727127163.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P718743138727127163.correct : P718743138727127163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P718743138727127163.f2, A048580.P718743138727127163.f1, A048580.P718743138727127163.a, A048580.P9275668782280333019.a] [A006012, A006012.P2662888881248971976.a]

end A048580

/-! ## A048580.P14553244580811546405

`floor(A113859(n)/2)`
-/

namespace A048580.P14553244580811546405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A113859 n : ℚ) / 2⌋

end

end A048580.P14553244580811546405

namespace A048580

/-- `floor(A113859(n)/2)` -/
def P14553244580811546405.Spec : Prop :=
  ∀ n, P14553244580811546405.a n = A048580 n

end A048580

/-! ## A048580.P1181479235570178064

`Δ[A204089(n+1)]`
-/

namespace A048580.P1181479235570178064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P1181479235570178064

namespace A048580

/-- `Δ[A204089(n+1)]` -/
def P1181479235570178064.Spec : Prop :=
  ∀ n, P1181479235570178064.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1181479235570178064.correct : P1181479235570178064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P1181479235570178064.f1, A048580.P1181479235570178064.a, A048580.P9275668782280333019.a] [A204089, A204089.P13946411282974147177.a]

end A048580

/-! ## A048580.P4579546019457110188

`Δ[A068912(2*n)]`
-/

namespace A048580.P4579546019457110188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068912 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P4579546019457110188

namespace A048580

/-- `Δ[A068912(2*n)]` -/
def P4579546019457110188.Spec : Prop :=
  ∀ n, P4579546019457110188.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4579546019457110188.correct : P4579546019457110188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P4579546019457110188.f1, A048580.P4579546019457110188.a, A048580.P9275668782280333019.a] [A068912, A068912.P9985970511912984352.a]

end A048580

/-! ## A048580.P11490129762644199474

`Δ[A217730(2*n)]`
-/

namespace A048580.P11490129762644199474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217730 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P11490129762644199474

namespace A048580

/-- `Δ[A217730(2*n)]` -/
def P11490129762644199474.Spec : Prop :=
  ∀ n, P11490129762644199474.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11490129762644199474.correct : P11490129762644199474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P11490129762644199474.f1, A048580.P11490129762644199474.a, A048580.P9275668782280333019.a] [A217730, A217730.P13250617641348565591.a]

end A048580

/-! ## A048580.P14520670675041635131

`Δ[A007068(Δ[n²])]`
-/

namespace A048580.P14520670675041635131
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007068 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048580.P14520670675041635131

namespace A048580

/-- `Δ[A007068(Δ[n²])]` -/
def P14520670675041635131.Spec : Prop :=
  ∀ n, P14520670675041635131.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14520670675041635131.correct : P14520670675041635131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P14520670675041635131.f2, A048580.P14520670675041635131.f1, A048580.P14520670675041635131.a, A048580.P9275668782280333019.a] [A007068, A007068.P13868158098468142425.a]

end A048580

/-! ## A048580.P14627836600233303419

`A007068(2*(n+1))`
-/

namespace A048580.P14627836600233303419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007068 (2 * (n + 1))

end

end A048580.P14627836600233303419

namespace A048580

/-- `A007068(2*(n+1))` -/
def P14627836600233303419.Spec : Prop :=
  ∀ n, P14627836600233303419.a n = A048580 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14627836600233303419.correct : P14627836600233303419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048580] [A048580.P14627836600233303419.a, A048580.P9275668782280333019.a] [A007068, A007068.P13868158098468142425.a]

end A048580

/-!
# A048581: Numerators of b(n) = (1/16^n)*(4/(8*n+1) - 2/(8*n+4) - 1/(8*n+5) - 1/(8*n+6)).

The programs for A048581, there is no canonical definition to state claims against.
-/

/-! ## A048581.P14821023660274450868

`A000265(A374580(n))`
-/

namespace A048581.P14821023660274450868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A374580 n).toNat

end

end A048581.P14821023660274450868

/-! ## A048581.P3306089045777422826

`A006530(4*A374580(n))`
-/

namespace A048581.P3306089045777422826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (4 * A374580 n).toNat

end

end A048581.P3306089045777422826

/-! ## A048581.P17411724797389156914

`A327656(A001222(3*n+4)*A374580(n))`
-/

namespace A048581.P17411724797389156914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327656 (A001222 (3 * n + 4) * A374580 n).toNat

end

end A048581.P17411724797389156914

/-! ## A048581.P5484619196106365262

`A327656(A210964(n)*A374580(n))`
-/

namespace A048581.P5484619196106365262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327656 (A210964 n * A374580 n).toNat

end

end A048581.P5484619196106365262

/-!
# A048582: Pisot sequence L(4,9).

The programs for A048582, the canonical program `A048582.P13621045150089118425` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048582 has offset 0).

The definition of A048582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048582.P13621045150089118425

`ceil(a(n-1)²/a(n-2))` with `a(0)=4, a(1)=9`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048582

/-- `ceil(a(n-1)²/a(n-2))` -/
def P13621045150089118425.Spec : Prop :=
  ∀ n, P13621045150089118425.a n = A048582 n

theorem P13621045150089118425.correct : P13621045150089118425.Spec := by
  intro n
  simp only [A048582]

end A048582

/-! ## A048582.P16430896921804507535

`ceil(a(n-1)/a(n-2)*a(n-1))` with `a(0)=4, a(1)=9`
-/

namespace A048582.P16430896921804507535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  ⌈(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌉

end

end A048582.P16430896921804507535

namespace A048582

/-- `ceil(a(n-1)/a(n-2)*a(n-1))` -/
def P16430896921804507535.Spec : Prop :=
  ∀ n, P16430896921804507535.a n = A048582 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16430896921804507535.correct : P16430896921804507535.Spec := by
  intro n
  simp only [A048582, Nat.add_sub_cancel, A048582.P16430896921804507535.a, A048582.P13621045150089118425.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048582

/-! ## A048582.P3730313348211697589

`floor((a(n-1)²-1)/a(n-2))+1` with `a(0)=4, a(1)=9`
-/

namespace A048582.P3730313348211697589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  ⌊(a (n - 1) ^ 2 - 1 : ℚ) / (a (n - 2) : ℚ)⌋ + 1

end

end A048582.P3730313348211697589

namespace A048582

/-- `floor((a(n-1)²-1)/a(n-2))+1` -/
def P3730313348211697589.Spec : Prop :=
  ∀ n, P3730313348211697589.a n = A048582 n

end A048582

/-!
# A048583: Pisot sequence L(5,6).

The programs for A048583, the canonical program `A048583.P12098355498081058521` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048583 has offset 0).

The definition of A048583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048583.P12098355498081058521

`ceil(a(n-1)²/a(n-2))` with `a(0)=5, a(1)=6`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048583

/-- `ceil(a(n-1)²/a(n-2))` -/
def P12098355498081058521.Spec : Prop :=
  ∀ n, P12098355498081058521.a n = A048583 n

theorem P12098355498081058521.correct : P12098355498081058521.Spec := by
  intro n
  simp only [A048583]

end A048583

/-! ## A048583.P1125641883604420177

`ceil(a(n-1)/a(n-2)*a(n-1))` with `a(0)=5, a(1)=6`
-/

namespace A048583.P1125641883604420177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 6] fun n a =>
  ⌈(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌉

end

end A048583.P1125641883604420177

namespace A048583

/-- `ceil(a(n-1)/a(n-2)*a(n-1))` -/
def P1125641883604420177.Spec : Prop :=
  ∀ n, P1125641883604420177.a n = A048583 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1125641883604420177.correct : P1125641883604420177.Spec := by
  intro n
  simp only [A048583, Nat.add_sub_cancel, A048583.P1125641883604420177.a, A048583.P12098355498081058521.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048583

/-! ## A048583.P1679934033148257180

`A048586(A004273(n)-n)-A000007(n)`
-/

namespace A048583.P1679934033148257180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048586 (A004273 n - (n : ℤ)).toNat - A000007 n

end

end A048583.P1679934033148257180

namespace A048583

/-- `A048586(A004273(n)-n)-A000007(n)` -/
def P1679934033148257180.Spec : Prop :=
  ∀ n, P1679934033148257180.a n = A048583 n

end A048583

/-! ## A048583.P267699009029760866

`A048586(A004273(n)-n)-A049283(2*n+1)`
-/

namespace A048583.P267699009029760866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048586 (A004273 n - (n : ℤ)).toNat - A049283 (2 * n + 1)

end

end A048583.P267699009029760866

namespace A048583

/-- `A048586(A004273(n)-n)-A049283(2*n+1)` -/
def P267699009029760866.Spec : Prop :=
  ∀ n, P267699009029760866.a n = A048583 n

end A048583

/-! ## A048583.P11291902846981689953

`A048586(A004273(n)-n)-A322585(2*n+1)`
-/

namespace A048583.P11291902846981689953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048586 (A004273 n - (n : ℤ)).toNat - A322585 (2 * n + 1)

end

end A048583.P11291902846981689953

namespace A048583

/-- `A048586(A004273(n)-n)-A322585(2*n+1)` -/
def P11291902846981689953.Spec : Prop :=
  ∀ n, P11291902846981689953.a n = A048583 n

end A048583

/-! ## A048583.P11023355133569286676

`A048586(A004273(n)-n)-A132952(A008578(n+2))`
-/

namespace A048583.P11023355133569286676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048586 (A004273 n - (n : ℤ)).toNat - A132952 (A008578 (n + 2)).toNat

end

end A048583.P11023355133569286676

namespace A048583

/-- `A048586(A004273(n)-n)-A132952(A008578(n+2))` -/
def P11023355133569286676.Spec : Prop :=
  ∀ n, P11023355133569286676.a n = A048583 n

end A048583

/-! ## A048583.P7319036084440258401

`ceil(A048586(n)/ratio[A048586(n)])`
-/

namespace A048583.P7319036084440258401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048586 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048586 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))⌉

end

end A048583.P7319036084440258401

namespace A048583

/-- `ceil(A048586(n)/ratio[A048586(n)])` -/
def P7319036084440258401.Spec : Prop :=
  ∀ n, P7319036084440258401.a n = A048583 n

end A048583

/-!
# A048584: Pisot sequence L(5,7).

The programs for A048584, the canonical program `A048584.P9091899586838581431` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048584 has offset 0).

The definition of A048584 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048584.P11780391491828113672

`ogf((5-3x-4x^2)/(1-2x+x^3))`
-/

namespace A048584.P11780391491828113672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -3, -4] [1, -2, 0, 1] n

end

end A048584.P11780391491828113672

namespace A048584

/-- `ogf((5-3x-4x^2)/(1-2x+x^3))` -/
def P11780391491828113672.Spec : Prop :=
  ∀ n, P11780391491828113672.a n = A048584 n

/-- Found by the tactic `generating_function`. -/
theorem P11780391491828113672.correct : P11780391491828113672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048584, Nat.add_sub_cancel, A048584.P11780391491828113672.a, A048584.P9091899586838581431.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048584

/-! ## A048584.P7570803267023873072

`A157725(n+4)`
-/

namespace A048584.P7570803267023873072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157725 (n + 4)

end

end A048584.P7570803267023873072

namespace A048584

/-- `A157725(n+4)` -/
def P7570803267023873072.Spec : Prop :=
  ∀ n, P7570803267023873072.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7570803267023873072.correct : P7570803267023873072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P7570803267023873072.a, A048584.P9091899586838581431.a] [A157725, A157725.P13486500630838488650.a, A000045, A000045.P11838749114346432762.a]

end A048584

/-! ## A048584.P17114666952846190686

`A000045(n+4)+2`
-/

namespace A048584.P17114666952846190686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + 2

end

end A048584.P17114666952846190686

namespace A048584

/-- `A000045(n+4)+2` -/
def P17114666952846190686.Spec : Prop :=
  ∀ n, P17114666952846190686.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17114666952846190686.correct : P17114666952846190686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P17114666952846190686.a, A048584.P9091899586838581431.a] [A000045, A000045.P11838749114346432762.a]

end A048584

/-! ## A048584.P9091899586838581431

`2*a(n-1)-a(n-3)` with `a(0)=5, a(1)=7, a(2)=10`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048584

/-- `2*a(n-1)-a(n-3)` -/
def P9091899586838581431.Spec : Prop :=
  ∀ n, P9091899586838581431.a n = A048584 n

theorem P9091899586838581431.correct : P9091899586838581431.Spec := by
  intro n
  simp only [A048584]

end A048584

/-! ## A048584.P4092583235940259107

`ceil(a(n-1)²/a(n-2))` with `a(0)=5, a(1)=7`
-/

namespace A048584.P4092583235940259107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 7] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048584.P4092583235940259107

namespace A048584

/-- `ceil(a(n-1)²/a(n-2))` -/
def P4092583235940259107.Spec : Prop :=
  ∀ n, P4092583235940259107.a n = A048584 n

end A048584

/-! ## A048584.P6684662027354560018

`∑[ogf((-5+3x+4x^2)/(-1+x+x^2))]`
-/

namespace A048584.P6684662027354560018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -3, -4] [1, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048584.P6684662027354560018

namespace A048584

/-- `∑[ogf((-5+3x+4x^2)/(-1+x+x^2))]` -/
def P6684662027354560018.Spec : Prop :=
  ∀ n, P6684662027354560018.a n = A048584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6684662027354560018.correct : P6684662027354560018.Spec := by
  sequence_tactic Tactics.keepers_merged [A048584] [A048584.P6684662027354560018.f1, A048584.P6684662027354560018.a, A048584.P9091899586838581431.a] []

end A048584

/-! ## A048584.P10987949588904798816

`floor(ϕ*a(n-1))-1` with `a(0)=5`
-/

namespace A048584.P10987949588904798816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌊Real.goldenRatio * (a (n - 1) : ℝ)⌋ - 1

end

end A048584.P10987949588904798816

namespace A048584

/-- `floor(ϕ*a(n-1))-1` -/
def P10987949588904798816.Spec : Prop :=
  ∀ n, P10987949588904798816.a n = A048584 n

end A048584

/-! ## A048584.P16966148589388240815

`ceil(ϕ*(a(n-1)-1))` with `a(0)=5`
-/

namespace A048584.P16966148589388240815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌈Real.goldenRatio * (a (n - 1) - 1 : ℝ)⌉

end

end A048584.P16966148589388240815

namespace A048584

/-- `ceil(ϕ*(a(n-1)-1))` -/
def P16966148589388240815.Spec : Prop :=
  ∀ n, P16966148589388240815.a n = A048584 n

end A048584

/-! ## A048584.P1285891239072568551

`round(ϕ*a(n-1))-1` with `a(0)=5`
-/

namespace A048584.P1285891239072568551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) - 1

end

end A048584.P1285891239072568551

namespace A048584

/-- `round(ϕ*a(n-1))-1` -/
def P1285891239072568551.Spec : Prop :=
  ∀ n, P1285891239072568551.a n = A048584 n

end A048584

/-! ## A048584.P7558211055898268465

`a(n-1)+a(n-2)-2` with `a(0)=5, a(1)=7`
-/

namespace A048584.P7558211055898268465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 7] fun n a =>
  a (n - 1) + (a (n - 2) - 2)

end

end A048584.P7558211055898268465

namespace A048584

/-- `a(n-1)+a(n-2)-2` -/
def P7558211055898268465.Spec : Prop :=
  ∀ n, P7558211055898268465.a n = A048584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7558211055898268465.correct : P7558211055898268465.Spec := by
  sequence_tactic Tactics.keepers_merged [A048584] [A048584.P7558211055898268465.a, A048584.P9091899586838581431.a] []

end A048584

/-! ## A048584.P3167223554777021296

`a(n-1)-(2-a(n-2))` with `a(0)=5, a(1)=7`
-/

namespace A048584.P3167223554777021296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 7] fun n a =>
  a (n - 1) - (2 - a (n - 2))

end

end A048584.P3167223554777021296

namespace A048584

/-- `a(n-1)-(2-a(n-2))` -/
def P3167223554777021296.Spec : Prop :=
  ∀ n, P3167223554777021296.a n = A048584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3167223554777021296.correct : P3167223554777021296.Spec := by
  sequence_tactic Tactics.keepers_merged [A048584] [A048584.P3167223554777021296.a, A048584.P9091899586838581431.a] []

end A048584

/-! ## A048584.P11267272599241930127

`A018910(n+1)`
-/

namespace A048584.P11267272599241930127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018910 (n + 1)

end

end A048584.P11267272599241930127

namespace A048584

/-- `A018910(n+1)` -/
def P11267272599241930127.Spec : Prop :=
  ∀ n, P11267272599241930127.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11267272599241930127.correct : P11267272599241930127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P11267272599241930127.a, A048584.P9091899586838581431.a] [A018910, A018910.P6801859677616987351.a]

end A048584

/-! ## A048584.P6071654099920601843

`A020706(n)+1`
-/

namespace A048584.P6071654099920601843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020706 n + 1

end

end A048584.P6071654099920601843

namespace A048584

/-- `A020706(n)+1` -/
def P6071654099920601843.Spec : Prop :=
  ∀ n, P6071654099920601843.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6071654099920601843.correct : P6071654099920601843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P6071654099920601843.a, A048584.P9091899586838581431.a] [A020706, A020706.P17542088062975438782.a, A000045, A000045.P11838749114346432762.a]

end A048584

/-! ## A048584.P14578055453420078442

`A020701(n)+2`
-/

namespace A048584.P14578055453420078442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n + 2

end

end A048584.P14578055453420078442

namespace A048584

/-- `A020701(n)+2` -/
def P14578055453420078442.Spec : Prop :=
  ∀ n, P14578055453420078442.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14578055453420078442.correct : P14578055453420078442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P14578055453420078442.a, A048584.P9091899586838581431.a] [A020701, A020701.P3023773977330208485.a]

end A048584

/-! ## A048584.P47378273993565384

`A048577(n+1)+1`
-/

namespace A048584.P47378273993565384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 (n + 1) + 1

end

end A048584.P47378273993565384

namespace A048584

/-- `A048577(n+1)+1` -/
def P47378273993565384.Spec : Prop :=
  ∀ n, P47378273993565384.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P47378273993565384.correct : P47378273993565384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P47378273993565384.a, A048584.P9091899586838581431.a] [A048577, A048577.P13834030148595370685.a]

end A048584

/-! ## A048584.P12191670701854988782

`A020695(n+1)+2`
-/

namespace A048584.P12191670701854988782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (n + 1) + 2

end

end A048584.P12191670701854988782

namespace A048584

/-- `A020695(n+1)+2` -/
def P12191670701854988782.Spec : Prop :=
  ∀ n, P12191670701854988782.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12191670701854988782.correct : P12191670701854988782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P12191670701854988782.a, A048584.P9091899586838581431.a] [A020695, A020695.P5292720263086745780.a]

end A048584

/-! ## A048584.P9395321321759272565

`A226271(n+2)+1`
-/

namespace A048584.P9395321321759272565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226271 (n + 2) + 1

end

end A048584.P9395321321759272565

namespace A048584

/-- `A226271(n+2)+1` -/
def P9395321321759272565.Spec : Prop :=
  ∀ n, P9395321321759272565.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9395321321759272565.correct : P9395321321759272565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P9395321321759272565.a, A048584.P9091899586838581431.a] [A226271, A226271.P11100721247909667798.a]

end A048584

/-! ## A048584.P10577422687523557105

`A071679(n+2)+2`
-/

namespace A048584.P10577422687523557105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071679 (n + 2) + 2

end

end A048584.P10577422687523557105

namespace A048584

/-- `A071679(n+2)+2` -/
def P10577422687523557105.Spec : Prop :=
  ∀ n, P10577422687523557105.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10577422687523557105.correct : P10577422687523557105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P10577422687523557105.a, A048584.P9091899586838581431.a] [A071679, A071679.P9681515211929280395.a]

end A048584

/-! ## A048584.P974464933173677139

`A169622(n+2)-1`
-/

namespace A048584.P974464933173677139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169622 (n + 2) - 1

end

end A048584.P974464933173677139

namespace A048584

/-- `A169622(n+2)-1` -/
def P974464933173677139.Spec : Prop :=
  ∀ n, P974464933173677139.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P974464933173677139.correct : P974464933173677139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P974464933173677139.a, A048584.P9091899586838581431.a] [A169622, A169622.P3758201145390346648.a, A000045, A000045.P11838749114346432762.a]

end A048584

/-! ## A048584.P13791735810469517111

`A373566(n+2)+2`
-/

namespace A048584.P13791735810469517111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373566 (n + 2) + 2

end

end A048584.P13791735810469517111

namespace A048584

/-- `A373566(n+2)+2` -/
def P13791735810469517111.Spec : Prop :=
  ∀ n, P13791735810469517111.a n = A048584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13791735810469517111.correct : P13791735810469517111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048584] [A048584.P13791735810469517111.a, A048584.P9091899586838581431.a] [A373566, A373566.P5157134453378657965.a]

end A048584

/-!
# A048585: Pisot sequence L(6,7).

The programs for A048585, the canonical program `A048585.P3093131361615934223` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048585 has offset 0).

The definition of A048585 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048585.P3093131361615934223

`2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` with `a(0)=6, a(1)=7, a(2)=9, a(3)=12`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048585

/-- `2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` -/
def P3093131361615934223.Spec : Prop :=
  ∀ n, P3093131361615934223.a n = A048585 n

theorem P3093131361615934223.correct : P3093131361615934223.Spec := by
  intro n
  simp only [A048585]

end A048585

/-! ## A048585.P14677819544928688862

`ceil(a(n-1)²/a(n-2))` with `a(0)=6, a(1)=7`
-/

namespace A048585.P14677819544928688862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 7] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048585.P14677819544928688862

namespace A048585

/-- `ceil(a(n-1)²/a(n-2))` -/
def P14677819544928688862.Spec : Prop :=
  ∀ n, P14677819544928688862.a n = A048585 n

end A048585

/-! ## A048585.P14599723869347645106

`∑[ogf((1+x^2)/(1-x-x^3))]+5`
-/

namespace A048585.P14599723869347645106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -1, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5

end

end A048585.P14599723869347645106

namespace A048585

/-- `∑[ogf((1+x^2)/(1-x-x^3))]+5` -/
def P14599723869347645106.Spec : Prop :=
  ∀ n, P14599723869347645106.a n = A048585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14599723869347645106.correct : P14599723869347645106.Spec := by
  sequence_tactic Tactics.keepers_merged [A048585] [A048585.P14599723869347645106.f1, A048585.P14599723869347645106.a, A048585.P3093131361615934223.a] []

end A048585

/-! ## A048585.P3085098556458425702

`a(n-1)+a(n-3)-3` with `a(0)=6, a(1)=7, a(2)=9`
-/

namespace A048585.P3085098556458425702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 7, 9] fun n a =>
  a (n - 1) + (a (n - 3) - 3)

end

end A048585.P3085098556458425702

namespace A048585

/-- `a(n-1)+a(n-3)-3` -/
def P3085098556458425702.Spec : Prop :=
  ∀ n, P3085098556458425702.a n = A048585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3085098556458425702.correct : P3085098556458425702.Spec := by
  sequence_tactic Tactics.keepers_merged [A048585] [A048585.P3085098556458425702.a, A048585.P3093131361615934223.a] []

end A048585

/-! ## A048585.P2133889469069570333

`a(n-1)-(3-a(n-3))` with `a(0)=6, a(1)=7, a(2)=9`
-/

namespace A048585.P2133889469069570333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 7, 9] fun n a =>
  a (n - 1) - (3 - a (n - 3))

end

end A048585.P2133889469069570333

namespace A048585

/-- `a(n-1)-(3-a(n-3))` -/
def P2133889469069570333.Spec : Prop :=
  ∀ n, P2133889469069570333.a n = A048585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2133889469069570333.correct : P2133889469069570333.Spec := by
  sequence_tactic Tactics.keepers_merged [A048585] [A048585.P2133889469069570333.a, A048585.P3093131361615934223.a] []

end A048585

/-! ## A048585.P14721065551263660303

`A048588(n)-1`
-/

namespace A048585.P14721065551263660303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048588 n - 1

end

end A048585.P14721065551263660303

namespace A048585

/-- `A048588(n)-1` -/
def P14721065551263660303.Spec : Prop :=
  ∀ n, P14721065551263660303.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14721065551263660303.correct : P14721065551263660303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P14721065551263660303.a, A048585.P3093131361615934223.a] [A048588, A048588.P373400505800299805.a]

end A048585

/-! ## A048585.P14677468273840748723

`∑[A068921(n)]+5`
-/

namespace A048585.P14677468273840748723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5

end

end A048585.P14677468273840748723

namespace A048585

/-- `∑[A068921(n)]+5` -/
def P14677468273840748723.Spec : Prop :=
  ∀ n, P14677468273840748723.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14677468273840748723.correct : P14677468273840748723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P14677468273840748723.f1, A048585.P14677468273840748723.a, A048585.P3093131361615934223.a] [A068921, A068921.P14390823611597591154.a]

end A048585

/-! ## A048585.P15125021722820873253

`A019527(n+3)+1`
-/

namespace A048585.P15125021722820873253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019527 (n + 3) + 1

end

end A048585.P15125021722820873253

namespace A048585

/-- `A019527(n+3)+1` -/
def P15125021722820873253.Spec : Prop :=
  ∀ n, P15125021722820873253.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15125021722820873253.correct : P15125021722820873253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P15125021722820873253.a, A048585.P3093131361615934223.a] [A019527, A019527.P2824217214792039722.a]

end A048585

/-! ## A048585.P198975241212788661

`A077868(n+1)+4`
-/

namespace A048585.P198975241212788661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077868 (n + 1) + 4

end

end A048585.P198975241212788661

namespace A048585

/-- `A077868(n+1)+4` -/
def P198975241212788661.Spec : Prop :=
  ∀ n, P198975241212788661.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P198975241212788661.correct : P198975241212788661.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P198975241212788661.a, A048585.P3093131361615934223.a] [A077868, A077868.P7634982257760008943.a]

end A048585

/-! ## A048585.P17568318319785134590

`A068921(n+3)+3`
-/

namespace A048585.P17568318319785134590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (n + 3) + 3

end

end A048585.P17568318319785134590

namespace A048585

/-- `A068921(n+3)+3` -/
def P17568318319785134590.Spec : Prop :=
  ∀ n, P17568318319785134590.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17568318319785134590.correct : P17568318319785134590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P17568318319785134590.a, A048585.P3093131361615934223.a] [A068921, A068921.P14390823611597591154.a]

end A048585

/-! ## A048585.P16262377822321416192

`A000930(n+4)+3`
-/

namespace A048585.P16262377822321416192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (n + 4) + 3

end

end A048585.P16262377822321416192

namespace A048585

/-- `A000930(n+4)+3` -/
def P16262377822321416192.Spec : Prop :=
  ∀ n, P16262377822321416192.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16262377822321416192.correct : P16262377822321416192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P16262377822321416192.a, A048585.P3093131361615934223.a] [A000930, A000930.P1809025983395262284.a]

end A048585

/-! ## A048585.P9739297471608450047

`∑[∑[A078012(n+1)]+1]+5`
-/

namespace A048585.P9739297471608450047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078012 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5

end

end A048585.P9739297471608450047

namespace A048585

/-- `∑[∑[A078012(n+1)]+1]+5` -/
def P9739297471608450047.Spec : Prop :=
  ∀ n, P9739297471608450047.a n = A048585 n

end A048585

/-! ## A048585.P11016127743603538035

`Δ[A020721(n)]+3`
-/

namespace A048585.P11016127743603538035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020721 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P11016127743603538035

namespace A048585

/-- `Δ[A020721(n)]+3` -/
def P11016127743603538035.Spec : Prop :=
  ∀ n, P11016127743603538035.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11016127743603538035.correct : P11016127743603538035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P11016127743603538035.f1, A048585.P11016127743603538035.a, A048585.P3093131361615934223.a] [A020721, A020721.P2221786006227013851.a, A020711, A020711.P16790827519031027951.a]

end A048585

/-! ## A048585.P16695117648697446108

`Δ[A020749(n)]+3`
-/

namespace A048585.P16695117648697446108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P16695117648697446108

namespace A048585

/-- `Δ[A020749(n)]+3` -/
def P16695117648697446108.Spec : Prop :=
  ∀ n, P16695117648697446108.a n = A048585 n

end A048585

/-! ## A048585.P5440471293077750893

`Δ[A048626(n)]+3`
-/

namespace A048585.P5440471293077750893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048626 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P5440471293077750893

namespace A048585

/-- `Δ[A048626(n)]+3` -/
def P5440471293077750893.Spec : Prop :=
  ∀ n, P5440471293077750893.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5440471293077750893.correct : P5440471293077750893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P5440471293077750893.f1, A048585.P5440471293077750893.a, A048585.P3093131361615934223.a] [A048626, A048626.P14176195167096725475.a]

end A048585

/-! ## A048585.P15015625413594501665

`Δ[A020711(n+1)]+3`
-/

namespace A048585.P15015625413594501665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P15015625413594501665

namespace A048585

/-- `Δ[A020711(n+1)]+3` -/
def P15015625413594501665.Spec : Prop :=
  ∀ n, P15015625413594501665.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15015625413594501665.correct : P15015625413594501665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P15015625413594501665.f1, A048585.P15015625413594501665.a, A048585.P3093131361615934223.a] [A020711, A020711.P16790827519031027951.a]

end A048585

/-! ## A048585.P16104507525931484370

`Δ[A020745(n+1)]+3`
-/

namespace A048585.P16104507525931484370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020745 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P16104507525931484370

namespace A048585

/-- `Δ[A020745(n+1)]+3` -/
def P16104507525931484370.Spec : Prop :=
  ∀ n, P16104507525931484370.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16104507525931484370.correct : P16104507525931484370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P16104507525931484370.f1, A048585.P16104507525931484370.a, A048585.P3093131361615934223.a] [A020745, A020745.P15050310323805390845.a]

end A048585

/-! ## A048585.P52579869163252022

`Δ[A048589(n+1)]+3`
-/

namespace A048585.P52579869163252022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048589 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P52579869163252022

namespace A048585

/-- `Δ[A048589(n+1)]+3` -/
def P52579869163252022.Spec : Prop :=
  ∀ n, P52579869163252022.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P52579869163252022.correct : P52579869163252022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P52579869163252022.f1, A048585.P52579869163252022.a, A048585.P3093131361615934223.a] [A048589, A048589.P13441729831796858036.a]

end A048585

/-! ## A048585.P838552445247375178

`Δ[A048591(n+1)]+3`
-/

namespace A048585.P838552445247375178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P838552445247375178

namespace A048585

/-- `Δ[A048591(n+1)]+3` -/
def P838552445247375178.Spec : Prop :=
  ∀ n, P838552445247375178.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P838552445247375178.correct : P838552445247375178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P838552445247375178.f1, A048585.P838552445247375178.a, A048585.P3093131361615934223.a] [A048591, A048591.P8521668911290940379.a]

end A048585

/-! ## A048585.P12653264341048099905

`Δ[A048625(n+1)]+3`
-/

namespace A048585.P12653264341048099905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048585.P12653264341048099905

namespace A048585

/-- `Δ[A048625(n+1)]+3` -/
def P12653264341048099905.Spec : Prop :=
  ∀ n, P12653264341048099905.a n = A048585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12653264341048099905.correct : P12653264341048099905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048585] [A048585.P12653264341048099905.f1, A048585.P12653264341048099905.a, A048585.P3093131361615934223.a] [A048625, A048625.P4891212532977413926.a]

end A048585

/-!
# A048586: Pisot sequence L(6,8).

The programs for A048586, the canonical program `A048586.P7483846372208091650` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048586 has offset 0).

The definition of A048586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048586.P7483846372208091650

`ceil(a(n-1)²/a(n-2))` with `a(0)=6, a(1)=8`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048586

/-- `ceil(a(n-1)²/a(n-2))` -/
def P7483846372208091650.Spec : Prop :=
  ∀ n, P7483846372208091650.a n = A048586 n

theorem P7483846372208091650.correct : P7483846372208091650.Spec := by
  intro n
  simp only [A048586]

end A048586

/-! ## A048586.P6138596178602497170

`ceil(a(n-1)/a(n-2)*a(n-1))` with `a(0)=6, a(1)=8`
-/

namespace A048586.P6138596178602497170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 8] fun n a =>
  ⌈(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌉

end

end A048586.P6138596178602497170

namespace A048586

/-- `ceil(a(n-1)/a(n-2)*a(n-1))` -/
def P6138596178602497170.Spec : Prop :=
  ∀ n, P6138596178602497170.a n = A048586 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6138596178602497170.correct : P6138596178602497170.Spec := by
  intro n
  simp only [A048586, Nat.add_sub_cancel, A048586.P6138596178602497170.a, A048586.P7483846372208091650.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A048586

/-! ## A048586.P12779489723054098985

`A048583(1+n)`
-/

namespace A048586.P12779489723054098985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048583 (1 + n)

end

end A048586.P12779489723054098985

namespace A048586

/-- `A048583(1+n)` -/
def P12779489723054098985.Spec : Prop :=
  ∀ n, P12779489723054098985.a n = A048586 n

end A048586

/-! ## A048586.P11112202106052954458

`record[A048583(abs(1-n))]`
-/

namespace A048586.P11112202106052954458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048583 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048586.P11112202106052954458

namespace A048586

/-- `record[A048583(abs(1-n))]` -/
def P11112202106052954458.Spec : Prop :=
  ∀ n, P11112202106052954458.a n = A048586 n

end A048586

/-! ## A048586.P13042065609393343114

`ratio[A048583(n)]*A048583(n)`
-/

namespace A048586.P13042065609393343114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048583 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A048583 n : ℚ)

end

end A048586.P13042065609393343114

namespace A048586

/-- `ratio[A048583(n)]*A048583(n)` -/
def P13042065609393343114.Spec : Prop :=
  ∀ n, P13042065609393343114.a n = (A048586 n : ℚ)

end A048586

/-!
# A048587: Pisot sequence L(6,10).

The programs for A048587, the canonical program `A048587.P18379089883551573958` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048587 has offset 0).

The definition of A048587 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048587.P18379089883551573958

`3*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=6, a(1)=10, a(2)=17, a(3)=29`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048587

/-- `3*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` -/
def P18379089883551573958.Spec : Prop :=
  ∀ n, P18379089883551573958.a n = A048587 n

theorem P18379089883551573958.correct : P18379089883551573958.Spec := by
  intro n
  simp only [A048587]

end A048587

/-! ## A048587.P3289667933362543931

`ceil(a(n-1)²/a(n-2))` with `a(0)=6, a(1)=10`
-/

namespace A048587.P3289667933362543931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 10] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048587.P3289667933362543931

namespace A048587

/-- `ceil(a(n-1)²/a(n-2))` -/
def P3289667933362543931.Spec : Prop :=
  ∀ n, P3289667933362543931.a n = A048587 n

end A048587

/-! ## A048587.P17041118696757266639

`record[a(n-2)-a(n-3)]+1` with `a(0)=5, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A048587.P17041118696757266639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 1, 0, 0] fun n f1 =>
  f1 (n - 2) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A048587.P17041118696757266639

namespace A048587

/-- `record[a(n-2)-a(n-3)]+1` -/
def P17041118696757266639.Spec : Prop :=
  ∀ n, P17041118696757266639.a n = A048587 n

end A048587

/-! ## A048587.P4410800400529516582

`floor(a(n-1)/a(n-2)*a(n-1))+1` with `a(0)=6, a(1)=10`
-/

namespace A048587.P4410800400529516582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 10] fun n a =>
  ⌊(a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ)⌋ + 1

end

end A048587.P4410800400529516582

namespace A048587

/-- `floor(a(n-1)/a(n-2)*a(n-1))+1` -/
def P4410800400529516582.Spec : Prop :=
  ∀ n, P4410800400529516582.a n = A048587 n

end A048587

/-! ## A048587.P6017176403766191523

`A020713(n)+1`
-/

namespace A048587.P6017176403766191523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020713 n + 1

end

end A048587.P6017176403766191523

namespace A048587

/-- `A020713(n)+1` -/
def P6017176403766191523.Spec : Prop :=
  ∀ n, P6017176403766191523.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6017176403766191523.correct : P6017176403766191523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P6017176403766191523.a, A048587.P18379089883551573958.a] [A020713, A020713.P9821176582521597793.a]

end A048587

/-! ## A048587.P299313256299009028

`A018908(n+2)`
-/

namespace A048587.P299313256299009028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018908 (n + 2)

end

end A048587.P299313256299009028

namespace A048587

/-- `A018908(n+2)` -/
def P299313256299009028.Spec : Prop :=
  ∀ n, P299313256299009028.a n = A048587 n

end A048587

/-! ## A048587.P18333357216131983395

`A289692(n+4)+2`
-/

namespace A048587.P18333357216131983395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289692 (n + 4) + 2

end

end A048587.P18333357216131983395

namespace A048587

/-- `A289692(n+4)+2` -/
def P18333357216131983395.Spec : Prop :=
  ∀ n, P18333357216131983395.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18333357216131983395.correct : P18333357216131983395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P18333357216131983395.a, A048587.P18379089883551573958.a] [A289692, A289692.P14903550405530179678.a]

end A048587

/-! ## A048587.P13710933996540152220

`A167385(2*n)+5`
-/

namespace A048587.P13710933996540152220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167385 (2 * n) + 5

end

end A048587.P13710933996540152220

namespace A048587

/-- `A167385(2*n)+5` -/
def P13710933996540152220.Spec : Prop :=
  ∀ n, P13710933996540152220.a n = A048587 n

end A048587

/-! ## A048587.P11103001029884586638

`A052954(2*n+9)`
-/

namespace A048587.P11103001029884586638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (2 * n + 9)

end

end A048587.P11103001029884586638

namespace A048587

/-- `A052954(2*n+9)` -/
def P11103001029884586638.Spec : Prop :=
  ∀ n, P11103001029884586638.a n = A048587 n

end A048587

/-! ## A048587.P18427557958473960378

`record[A018908(abs(2-n))]`
-/

namespace A048587.P18427557958473960378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018908 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048587.P18427557958473960378

namespace A048587

/-- `record[A018908(abs(2-n))]` -/
def P18427557958473960378.Spec : Prop :=
  ∀ n, P18427557958473960378.a n = A048587 n

end A048587

/-! ## A048587.P15833722536072195033

`∑[A005251(n+4)]+4`
-/

namespace A048587.P15833722536072195033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A048587.P15833722536072195033

namespace A048587

/-- `∑[A005251(n+4)]+4` -/
def P15833722536072195033.Spec : Prop :=
  ∀ n, P15833722536072195033.a n = A048587 n

end A048587

/-! ## A048587.P11771475830907999338

`A096231(2*(n+1))+1`
-/

namespace A048587.P11771475830907999338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096231 (2 * (n + 1)) + 1

end

end A048587.P11771475830907999338

namespace A048587

/-- `A096231(2*(n+1))+1` -/
def P11771475830907999338.Spec : Prop :=
  ∀ n, P11771475830907999338.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11771475830907999338.correct : P11771475830907999338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P11771475830907999338.a, A048587.P18379089883551573958.a] [A096231, A096231.P7992843961940252193.a]

end A048587

/-! ## A048587.P7132475569646945069

`A054405(2*(n+1))+3`
-/

namespace A048587.P7132475569646945069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054405 (2 * (n + 1)) + 3

end

end A048587.P7132475569646945069

namespace A048587

/-- `A054405(2*(n+1))+3` -/
def P7132475569646945069.Spec : Prop :=
  ∀ n, P7132475569646945069.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7132475569646945069.correct : P7132475569646945069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P7132475569646945069.a, A048587.P18379089883551573958.a] [A054405, A054405.P17452862411664086916.a]

end A048587

/-! ## A048587.P15192602852531106985

`A164315(2*n+1)+4`
-/

namespace A048587.P15192602852531106985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164315 (2 * n + 1) + 4

end

end A048587.P15192602852531106985

namespace A048587

/-- `A164315(2*n+1)+4` -/
def P15192602852531106985.Spec : Prop :=
  ∀ n, P15192602852531106985.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15192602852531106985.correct : P15192602852531106985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P15192602852531106985.a, A048587.P18379089883551573958.a] [A164315, A164315.P11146707186830332075.a]

end A048587

/-! ## A048587.P2222138652260470820

`A164001(2*n+5)+1`
-/

namespace A048587.P2222138652260470820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164001 (2 * n + 5) + 1

end

end A048587.P2222138652260470820

namespace A048587

/-- `A164001(2*n+5)+1` -/
def P2222138652260470820.Spec : Prop :=
  ∀ n, P2222138652260470820.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2222138652260470820.correct : P2222138652260470820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P2222138652260470820.a, A048587.P18379089883551573958.a] [A164001, A164001.P3609606338369027636.a]

end A048587

/-! ## A048587.P8858383399961253519

`A023434(2*n+5)+2`
-/

namespace A048587.P8858383399961253519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 (2 * n + 5) + 2

end

end A048587.P8858383399961253519

namespace A048587

/-- `A023434(2*n+5)+2` -/
def P8858383399961253519.Spec : Prop :=
  ∀ n, P8858383399961253519.a n = A048587 n

end A048587

/-! ## A048587.P4726243119869722840

`A228361(2*n+7)+1`
-/

namespace A048587.P4726243119869722840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228361 (2 * n + 7) + 1

end

end A048587.P4726243119869722840

namespace A048587

/-- `A228361(2*n+7)+1` -/
def P4726243119869722840.Spec : Prop :=
  ∀ n, P4726243119869722840.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4726243119869722840.correct : P4726243119869722840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P4726243119869722840.a, A048587.P18379089883551573958.a] [A228361, A228361.P1439323994946294722.a]

end A048587

/-! ## A048587.P2284049191626625927

`a(n-1)+A077855(n)+1` with `a(0)=6`
-/

namespace A048587.P2284049191626625927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) + (A077855 n + 1)

end

end A048587.P2284049191626625927

namespace A048587

/-- `a(n-1)+A077855(n)+1` -/
def P2284049191626625927.Spec : Prop :=
  ∀ n, P2284049191626625927.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2284049191626625927.correct : P2284049191626625927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P2284049191626625927.a, A048587.P18379089883551573958.a] [A077855, A077855.P15362185107991144960.a]

end A048587

/-! ## A048587.P14887055100164400839

`A134816(2*n+5)+a(n-1)` with `a(0)=6`
-/

namespace A048587.P14887055100164400839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A134816 (2 * n + 5) + a (n - 1)

end

end A048587.P14887055100164400839

namespace A048587

/-- `A134816(2*n+5)+a(n-1)` -/
def P14887055100164400839.Spec : Prop :=
  ∀ n, P14887055100164400839.a n = A048587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14887055100164400839.correct : P14887055100164400839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048587] [A048587.P14887055100164400839.a, A048587.P18379089883551573958.a] [A134816, A134816.P8825365697420007670.a]

end A048587

/-! ## A048587.P17600937985912545532

`A134816(A020742(n)+1)+1`
-/

namespace A048587.P17600937985912545532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (A020742 n + 1).toNat + 1

end

end A048587.P17600937985912545532

namespace A048587

/-- `A134816(A020742(n)+1)+1` -/
def P17600937985912545532.Spec : Prop :=
  ∀ n, P17600937985912545532.a n = A048587 n

end A048587

/-!
# A048588: Pisot sequence L(7,8).

The programs for A048588, the canonical program `A048588.P373400505800299805` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048588 has offset 0).

The definition of A048588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048588.P373400505800299805

`2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` with `a(0)=7, a(1)=8, a(2)=10, a(3)=13`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048588

/-- `2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` -/
def P373400505800299805.Spec : Prop :=
  ∀ n, P373400505800299805.a n = A048588 n

theorem P373400505800299805.correct : P373400505800299805.Spec := by
  intro n
  simp only [A048588]

end A048588

/-! ## A048588.P18273465758842850471

`ceil(a(n-1)²/a(n-2))` with `a(0)=7, a(1)=8`
-/

namespace A048588.P18273465758842850471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 8] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048588.P18273465758842850471

namespace A048588

/-- `ceil(a(n-1)²/a(n-2))` -/
def P18273465758842850471.Spec : Prop :=
  ∀ n, P18273465758842850471.a n = A048588 n

end A048588

/-! ## A048588.P18364964209649638833

`∑[ogf((1+x^2)/(1-x-x^3))]+6`
-/

namespace A048588.P18364964209649638833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -1, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A048588.P18364964209649638833

namespace A048588

/-- `∑[ogf((1+x^2)/(1-x-x^3))]+6` -/
def P18364964209649638833.Spec : Prop :=
  ∀ n, P18364964209649638833.a n = A048588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18364964209649638833.correct : P18364964209649638833.Spec := by
  sequence_tactic Tactics.keepers_merged [A048588] [A048588.P18364964209649638833.f1, A048588.P18364964209649638833.a, A048588.P373400505800299805.a] []

end A048588

/-! ## A048588.P16516714547946211437

`a(n-1)+a(n-3)-4` with `a(0)=7, a(1)=8, a(2)=10`
-/

namespace A048588.P16516714547946211437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 8, 10] fun n a =>
  a (n - 1) + (a (n - 3) - 4)

end

end A048588.P16516714547946211437

namespace A048588

/-- `a(n-1)+a(n-3)-4` -/
def P16516714547946211437.Spec : Prop :=
  ∀ n, P16516714547946211437.a n = A048588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16516714547946211437.correct : P16516714547946211437.Spec := by
  sequence_tactic Tactics.keepers_merged [A048588] [A048588.P16516714547946211437.a, A048588.P373400505800299805.a] []

end A048588

/-! ## A048588.P2026005729127236302

`a(n-1)-(4-a(n-3))` with `a(0)=7, a(1)=8, a(2)=10`
-/

namespace A048588.P2026005729127236302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 8, 10] fun n a =>
  a (n - 1) - (4 - a (n - 3))

end

end A048588.P2026005729127236302

namespace A048588

/-- `a(n-1)-(4-a(n-3))` -/
def P2026005729127236302.Spec : Prop :=
  ∀ n, P2026005729127236302.a n = A048588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2026005729127236302.correct : P2026005729127236302.Spec := by
  sequence_tactic Tactics.keepers_merged [A048588] [A048588.P2026005729127236302.a, A048588.P373400505800299805.a] []

end A048588

/-! ## A048588.P2285092195209294474

`A048585(n)+1`
-/

namespace A048588.P2285092195209294474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048585 n + 1

end

end A048588.P2285092195209294474

namespace A048588

/-- `A048585(n)+1` -/
def P2285092195209294474.Spec : Prop :=
  ∀ n, P2285092195209294474.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2285092195209294474.correct : P2285092195209294474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P2285092195209294474.a, A048588.P373400505800299805.a] [A048585, A048585.P3093131361615934223.a]

end A048588

/-! ## A048588.P805564756725663256

`∑[A068921(n)]+6`
-/

namespace A048588.P805564756725663256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A048588.P805564756725663256

namespace A048588

/-- `∑[A068921(n)]+6` -/
def P805564756725663256.Spec : Prop :=
  ∀ n, P805564756725663256.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P805564756725663256.correct : P805564756725663256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P805564756725663256.f1, A048588.P805564756725663256.a, A048588.P373400505800299805.a] [A068921, A068921.P14390823611597591154.a]

end A048588

/-! ## A048588.P15703913086083650401

`A019527(n+3)+2`
-/

namespace A048588.P15703913086083650401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019527 (n + 3) + 2

end

end A048588.P15703913086083650401

namespace A048588

/-- `A019527(n+3)+2` -/
def P15703913086083650401.Spec : Prop :=
  ∀ n, P15703913086083650401.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15703913086083650401.correct : P15703913086083650401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P15703913086083650401.a, A048588.P373400505800299805.a] [A019527, A019527.P2824217214792039722.a]

end A048588

/-! ## A048588.P15855890012821356561

`A077868(n+1)+5`
-/

namespace A048588.P15855890012821356561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077868 (n + 1) + 5

end

end A048588.P15855890012821356561

namespace A048588

/-- `A077868(n+1)+5` -/
def P15855890012821356561.Spec : Prop :=
  ∀ n, P15855890012821356561.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15855890012821356561.correct : P15855890012821356561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P15855890012821356561.a, A048588.P373400505800299805.a] [A077868, A077868.P7634982257760008943.a]

end A048588

/-! ## A048588.P17754741128185961768

`A068921(n+3)+4`
-/

namespace A048588.P17754741128185961768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (n + 3) + 4

end

end A048588.P17754741128185961768

namespace A048588

/-- `A068921(n+3)+4` -/
def P17754741128185961768.Spec : Prop :=
  ∀ n, P17754741128185961768.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17754741128185961768.correct : P17754741128185961768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P17754741128185961768.a, A048588.P373400505800299805.a] [A068921, A068921.P14390823611597591154.a]

end A048588

/-! ## A048588.P6524616477156354017

`A000930(n+4)+4`
-/

namespace A048588.P6524616477156354017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (n + 4) + 4

end

end A048588.P6524616477156354017

namespace A048588

/-- `A000930(n+4)+4` -/
def P6524616477156354017.Spec : Prop :=
  ∀ n, P6524616477156354017.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6524616477156354017.correct : P6524616477156354017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P6524616477156354017.a, A048588.P373400505800299805.a] [A000930, A000930.P1809025983395262284.a]

end A048588

/-! ## A048588.P15595761884433287533

`A170933(n)+A078012(n+1)`
-/

namespace A048588.P15595761884433287533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170933 n + A078012 (n + 1)

end

end A048588.P15595761884433287533

namespace A048588

/-- `A170933(n)+A078012(n+1)` -/
def P15595761884433287533.Spec : Prop :=
  ∀ n, P15595761884433287533.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15595761884433287533.correct : P15595761884433287533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P15595761884433287533.a, A048588.P373400505800299805.a] [A078012, A078012.P4969154744621373532.a, A170933, A170933.P2332904652128649682.a, A000930, A000930.P1809025983395262284.a]

end A048588

/-! ## A048588.P11111722098296855098

`2*A170934(n)-A078012(n)`
-/

namespace A048588.P11111722098296855098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A170934 n - A078012 n

end

end A048588.P11111722098296855098

namespace A048588

/-- `2*A170934(n)-A078012(n)` -/
def P11111722098296855098.Spec : Prop :=
  ∀ n, P11111722098296855098.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11111722098296855098.correct : P11111722098296855098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P11111722098296855098.a, A048588.P373400505800299805.a] [A078012, A078012.P4969154744621373532.a, A170934, A170934.P13846523480904168990.a]

end A048588

/-! ## A048588.P13316598379549542837

`A176895(A006257(n))+A020711(abs(1-n))-1`
-/

namespace A048588.P13316598379549542837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176895 (A006257 n).toNat + (A020711 |1 - (n : ℤ)|.toNat - 1)

end

end A048588.P13316598379549542837

namespace A048588

/-- `A176895(A006257(n))+A020711(abs(1-n))-1` -/
def P13316598379549542837.Spec : Prop :=
  ∀ n, P13316598379549542837.a n = A048588 n

end A048588

/-! ## A048588.P5767387865756556933

`ceil(A048591(n)/ratio[A048591(n)])`
-/

namespace A048588.P5767387865756556933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048591 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))⌉

end

end A048588.P5767387865756556933

namespace A048588

/-- `ceil(A048591(n)/ratio[A048591(n)])` -/
def P5767387865756556933.Spec : Prop :=
  ∀ n, P5767387865756556933.a n = A048588 n

end A048588

/-! ## A048588.P11991502206033294521

`Δ[A020721(n)]+4`
-/

namespace A048588.P11991502206033294521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020721 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A048588.P11991502206033294521

namespace A048588

/-- `Δ[A020721(n)]+4` -/
def P11991502206033294521.Spec : Prop :=
  ∀ n, P11991502206033294521.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11991502206033294521.correct : P11991502206033294521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P11991502206033294521.f1, A048588.P11991502206033294521.a, A048588.P373400505800299805.a] [A020721, A020721.P2221786006227013851.a, A020711, A020711.P16790827519031027951.a]

end A048588

/-! ## A048588.P12867715274537486541

`Δ[A020749(n)]+4`
-/

namespace A048588.P12867715274537486541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A048588.P12867715274537486541

namespace A048588

/-- `Δ[A020749(n)]+4` -/
def P12867715274537486541.Spec : Prop :=
  ∀ n, P12867715274537486541.a n = A048588 n

end A048588

/-! ## A048588.P15271793341292903640

`Δ[A048626(n)]+4`
-/

namespace A048588.P15271793341292903640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048626 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A048588.P15271793341292903640

namespace A048588

/-- `Δ[A048626(n)]+4` -/
def P15271793341292903640.Spec : Prop :=
  ∀ n, P15271793341292903640.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15271793341292903640.correct : P15271793341292903640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P15271793341292903640.f1, A048588.P15271793341292903640.a, A048588.P373400505800299805.a] [A048626, A048626.P14176195167096725475.a]

end A048588

/-! ## A048588.P13163288208258530005

`Δ[A020711(n+1)]+4`
-/

namespace A048588.P13163288208258530005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A048588.P13163288208258530005

namespace A048588

/-- `Δ[A020711(n+1)]+4` -/
def P13163288208258530005.Spec : Prop :=
  ∀ n, P13163288208258530005.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13163288208258530005.correct : P13163288208258530005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P13163288208258530005.f1, A048588.P13163288208258530005.a, A048588.P373400505800299805.a] [A020711, A020711.P16790827519031027951.a]

end A048588

/-! ## A048588.P8014452971714581033

`Δ[A020745(n+1)]+4`
-/

namespace A048588.P8014452971714581033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020745 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A048588.P8014452971714581033

namespace A048588

/-- `Δ[A020745(n+1)]+4` -/
def P8014452971714581033.Spec : Prop :=
  ∀ n, P8014452971714581033.a n = A048588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8014452971714581033.correct : P8014452971714581033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048588] [A048588.P8014452971714581033.f1, A048588.P8014452971714581033.a, A048588.P373400505800299805.a] [A020745, A020745.P15050310323805390845.a]

end A048588

/-!
# A048589: Pisot sequence L(7,9).

The programs for A048589, the canonical program `A048589.P13441729831796858036` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048589 has offset 0).

The definition of A048589 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048589.P13441729831796858036

`2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` with `a(0)=7, a(1)=9, a(2)=12, a(3)=16`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048589

/-- `2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` -/
def P13441729831796858036.Spec : Prop :=
  ∀ n, P13441729831796858036.a n = A048589 n

theorem P13441729831796858036.correct : P13441729831796858036.Spec := by
  intro n
  simp only [A048589]

end A048589

/-! ## A048589.P5118181842391168093

`ceil(a(n-1)²/a(n-2))` with `a(0)=7, a(1)=9`
-/

namespace A048589.P5118181842391168093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 9] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048589.P5118181842391168093

namespace A048589

/-- `ceil(a(n-1)²/a(n-2))` -/
def P5118181842391168093.Spec : Prop :=
  ∀ n, P5118181842391168093.a n = A048589 n

end A048589

/-! ## A048589.P7119249460836816137

`∑[a(n-1)+a(n-3)]` with `a(0)=7, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A048589.P7119249460836816137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 2, 3, 4] fun n f1 =>
  f1 (n - 1) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048589.P7119249460836816137

namespace A048589

/-- `∑[a(n-1)+a(n-3)]` -/
def P7119249460836816137.Spec : Prop :=
  ∀ n, (P7119249460836816137.a n : ℤ) = A048589 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7119249460836816137.correct : P7119249460836816137.Spec := by
  sequence_tactic Tactics.keepers_merged [A048589] [A048589.P7119249460836816137.f1, A048589.P7119249460836816137.a, A048589.P13441729831796858036.a] []

end A048589

/-! ## A048589.P3884448962249736427

`A048585(1+n)`
-/

namespace A048589.P3884448962249736427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048585 (1 + n)

end

end A048589.P3884448962249736427

namespace A048589

/-- `A048585(1+n)` -/
def P3884448962249736427.Spec : Prop :=
  ∀ n, P3884448962249736427.a n = A048589 n

end A048589

/-! ## A048589.P15963882779890177610

`A020711(n)+2`
-/

namespace A048589.P15963882779890177610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020711 n + 2

end

end A048589.P15963882779890177610

namespace A048589

/-- `A020711(n)+2` -/
def P15963882779890177610.Spec : Prop :=
  ∀ n, P15963882779890177610.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15963882779890177610.correct : P15963882779890177610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P15963882779890177610.a, A048589.P13441729831796858036.a] [A020711, A020711.P16790827519031027951.a]

end A048589

/-! ## A048589.P15848257416047115170

`A048591(n)-1`
-/

namespace A048589.P15848257416047115170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048591 n - 1

end

end A048589.P15848257416047115170

namespace A048589

/-- `A048591(n)-1` -/
def P15848257416047115170.Spec : Prop :=
  ∀ n, P15848257416047115170.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15848257416047115170.correct : P15848257416047115170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P15848257416047115170.a, A048589.P13441729831796858036.a] [A048591, A048591.P8521668911290940379.a]

end A048589

/-! ## A048589.P12907888103020307015

`A048625(n)+3`
-/

namespace A048589.P12907888103020307015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048625 n + 3

end

end A048589.P12907888103020307015

namespace A048589

/-- `A048625(n)+3` -/
def P12907888103020307015.Spec : Prop :=
  ∀ n, P12907888103020307015.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12907888103020307015.correct : P12907888103020307015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P12907888103020307015.a, A048589.P13441729831796858036.a] [A048625, A048625.P4891212532977413926.a]

end A048589

/-! ## A048589.P11526572745338495707

`A020745(n)+4`
-/

namespace A048589.P11526572745338495707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020745 n + 4

end

end A048589.P11526572745338495707

namespace A048589

/-- `A020745(n)+4` -/
def P11526572745338495707.Spec : Prop :=
  ∀ n, P11526572745338495707.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11526572745338495707.correct : P11526572745338495707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P11526572745338495707.a, A048589.P13441729831796858036.a] [A020745, A020745.P15050310323805390845.a]

end A048589

/-! ## A048589.P5444860230814498412

`A048588(n+1)-1`
-/

namespace A048589.P5444860230814498412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048588 (n + 1) - 1

end

end A048589.P5444860230814498412

namespace A048589

/-- `A048588(n+1)-1` -/
def P5444860230814498412.Spec : Prop :=
  ∀ n, P5444860230814498412.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5444860230814498412.correct : P5444860230814498412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P5444860230814498412.a, A048589.P13441729831796858036.a] [A048588, A048588.P373400505800299805.a]

end A048589

/-! ## A048589.P7088295869672060944

`A077868(n+2)+4`
-/

namespace A048589.P7088295869672060944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077868 (n + 2) + 4

end

end A048589.P7088295869672060944

namespace A048589

/-- `A077868(n+2)+4` -/
def P7088295869672060944.Spec : Prop :=
  ∀ n, P7088295869672060944.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7088295869672060944.correct : P7088295869672060944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P7088295869672060944.a, A048589.P13441729831796858036.a] [A077868, A077868.P7634982257760008943.a]

end A048589

/-! ## A048589.P10501660788392128957

`A068921(n+4)+3`
-/

namespace A048589.P10501660788392128957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (n + 4) + 3

end

end A048589.P10501660788392128957

namespace A048589

/-- `A068921(n+4)+3` -/
def P10501660788392128957.Spec : Prop :=
  ∀ n, P10501660788392128957.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10501660788392128957.correct : P10501660788392128957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P10501660788392128957.a, A048589.P13441729831796858036.a] [A068921, A068921.P14390823611597591154.a]

end A048589

/-! ## A048589.P3417353943925889915

`A000930(n+5)+3`
-/

namespace A048589.P3417353943925889915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (n + 5) + 3

end

end A048589.P3417353943925889915

namespace A048589

/-- `A000930(n+5)+3` -/
def P3417353943925889915.Spec : Prop :=
  ∀ n, P3417353943925889915.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3417353943925889915.correct : P3417353943925889915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P3417353943925889915.a, A048589.P13441729831796858036.a] [A000930, A000930.P1809025983395262284.a]

end A048589

/-! ## A048589.P4776807163035579691

`record[A048585(abs(1-n))]`
-/

namespace A048589.P4776807163035579691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048585 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048589.P4776807163035579691

namespace A048589

/-- `record[A048585(abs(1-n))]` -/
def P4776807163035579691.Spec : Prop :=
  ∀ n, P4776807163035579691.a n = A048589 n

end A048589

/-! ## A048589.P80416177271176026

`A164316(n)+A170933(n)-1`
-/

namespace A048589.P80416177271176026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164316 n + (A170933 n - 1)

end

end A048589.P80416177271176026

namespace A048589

/-- `A164316(n)+A170933(n)-1` -/
def P80416177271176026.Spec : Prop :=
  ∀ n, P80416177271176026.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P80416177271176026.correct : P80416177271176026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P80416177271176026.a, A048589.P13441729831796858036.a] [A164316, A164316.P12866514260650039071.a, A170933, A170933.P2332904652128649682.a, A000930, A000930.P1809025983395262284.a]

end A048589

/-! ## A048589.P17411757809286114575

`2*A020711(n)-A020745(n)`
-/

namespace A048589.P17411757809286114575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020711 n - A020745 n

end

end A048589.P17411757809286114575

namespace A048589

/-- `2*A020711(n)-A020745(n)` -/
def P17411757809286114575.Spec : Prop :=
  ∀ n, P17411757809286114575.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17411757809286114575.correct : P17411757809286114575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P17411757809286114575.a, A048589.P13441729831796858036.a] [A020711, A020711.P16790827519031027951.a, A020745, A020745.P15050310323805390845.a]

end A048589

/-! ## A048589.P12369973812683704774

`Δ[∑[A048588(n)]-n]`
-/

namespace A048589.P12369973812683704774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048588 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048589.P12369973812683704774

namespace A048589

/-- `Δ[∑[A048588(n)]-n]` -/
def P12369973812683704774.Spec : Prop :=
  ∀ n, P12369973812683704774.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12369973812683704774.correct : P12369973812683704774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P12369973812683704774.f2, A048589.P12369973812683704774.f1, A048589.P12369973812683704774.a, A048589.P13441729831796858036.a] [A048588, A048588.P373400505800299805.a]

end A048589

/-! ## A048589.P13157667203647815043

`Δ[A020721(n+1)]+3`
-/

namespace A048589.P13157667203647815043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020721 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048589.P13157667203647815043

namespace A048589

/-- `Δ[A020721(n+1)]+3` -/
def P13157667203647815043.Spec : Prop :=
  ∀ n, P13157667203647815043.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13157667203647815043.correct : P13157667203647815043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P13157667203647815043.f1, A048589.P13157667203647815043.a, A048589.P13441729831796858036.a] [A020721, A020721.P2221786006227013851.a, A020711, A020711.P16790827519031027951.a]

end A048589

/-! ## A048589.P6054253021156085458

`Δ[A020749(n+1)]+3`
-/

namespace A048589.P6054253021156085458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048589.P6054253021156085458

namespace A048589

/-- `Δ[A020749(n+1)]+3` -/
def P6054253021156085458.Spec : Prop :=
  ∀ n, P6054253021156085458.a n = A048589 n

end A048589

/-! ## A048589.P6293408947452952541

`Δ[A048626(n+1)]+3`
-/

namespace A048589.P6293408947452952541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048626 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048589.P6293408947452952541

namespace A048589

/-- `Δ[A048626(n+1)]+3` -/
def P6293408947452952541.Spec : Prop :=
  ∀ n, P6293408947452952541.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6293408947452952541.correct : P6293408947452952541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P6293408947452952541.f1, A048589.P6293408947452952541.a, A048589.P13441729831796858036.a] [A048626, A048626.P14176195167096725475.a]

end A048589

/-! ## A048589.P8493459269190749176

`Δ[A224868(n+1)]+3`
-/

namespace A048589.P8493459269190749176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224868 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A048589.P8493459269190749176

namespace A048589

/-- `Δ[A224868(n+1)]+3` -/
def P8493459269190749176.Spec : Prop :=
  ∀ n, P8493459269190749176.a n = A048589 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8493459269190749176.correct : P8493459269190749176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048589] [A048589.P8493459269190749176.f1, A048589.P8493459269190749176.a, A048589.P13441729831796858036.a] [A224868, A224868.P14145327682528409891.f1, A224868.P14145327682528409891.a]

end A048589

/-!
# A048590: Pisot sequence L(8,9).

The programs for A048590, the canonical program `A048590.P14421473332658495931` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048590 has offset 0).

The definition of A048590 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048590.P14421473332658495931

`2*a(n-1)-a(n-2)+a(n-4)-a(n-5)` with `a(0)=8, a(1)=9, a(2)=11, a(3)=14, a(4)=18, a(5)=24`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048590

/-- `2*a(n-1)-a(n-2)+a(n-4)-a(n-5)` -/
def P14421473332658495931.Spec : Prop :=
  ∀ n, P14421473332658495931.a n = A048590 n

theorem P14421473332658495931.correct : P14421473332658495931.Spec := by
  intro n
  simp only [A048590]

end A048590

/-! ## A048590.P8237248526088960895

`ceil(a(n-1)²/a(n-2))` with `a(0)=8, a(1)=9`
-/

namespace A048590.P8237248526088960895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 9] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048590.P8237248526088960895

namespace A048590

/-- `ceil(a(n-1)²/a(n-2))` -/
def P8237248526088960895.Spec : Prop :=
  ∀ n, P8237248526088960895.a n = A048590 n

end A048590

/-! ## A048590.P11967565757355431476

`A048592(n)-1`
-/

namespace A048590.P11967565757355431476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048592 n - 1

end

end A048590.P11967565757355431476

namespace A048590

/-- `A048592(n)-1` -/
def P11967565757355431476.Spec : Prop :=
  ∀ n, P11967565757355431476.a n = A048590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11967565757355431476.correct : P11967565757355431476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048590] [A048590.P11967565757355431476.a, A048590.P14421473332658495931.a] [A048592, A048592.P17357701784516629224.a]

end A048590

/-! ## A048590.P8419025054890332115

`∑[record[A226517(n)]]+8`
-/

namespace A048590.P8419025054890332115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226517 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8

end

end A048590.P8419025054890332115

namespace A048590

/-- `∑[record[A226517(n)]]+8` -/
def P8419025054890332115.Spec : Prop :=
  ∀ n, P8419025054890332115.a n = A048590 n

end A048590

/-! ## A048590.P17130103368305419331

`A224820(A000217(n+9)-9-A004273(n))`
-/

namespace A048590.P17130103368305419331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224820 (A000217 (n + 9) - 9 - A004273 n).toNat

end

end A048590.P17130103368305419331

namespace A048590

/-- `A224820(A000217(n+9)-9-A004273(n))` -/
def P17130103368305419331.Spec : Prop :=
  ∀ n, P17130103368305419331.a n = A048590 n

end A048590

/-!
# A048591: Pisot sequence L(8,10).

The programs for A048591, the canonical program `A048591.P8521668911290940379` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048591 has offset 0).

The definition of A048591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048591.P8521668911290940379

`2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` with `a(0)=8, a(1)=10, a(2)=13, a(3)=17`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048591

/-- `2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` -/
def P8521668911290940379.Spec : Prop :=
  ∀ n, P8521668911290940379.a n = A048591 n

theorem P8521668911290940379.correct : P8521668911290940379.Spec := by
  intro n
  simp only [A048591]

end A048591

/-! ## A048591.P10570468423174134784

`ceil(a(n-1)²/a(n-2))` with `a(0)=8, a(1)=10`
-/

namespace A048591.P10570468423174134784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 10] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048591.P10570468423174134784

namespace A048591

/-- `ceil(a(n-1)²/a(n-2))` -/
def P10570468423174134784.Spec : Prop :=
  ∀ n, P10570468423174134784.a n = A048591 n

end A048591

/-! ## A048591.P4339367614867153650

`∑[a(n-1)+a(n-3)]` with `a(0)=8, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A048591.P4339367614867153650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 2, 3, 4] fun n f1 =>
  f1 (n - 1) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048591.P4339367614867153650

namespace A048591

/-- `∑[a(n-1)+a(n-3)]` -/
def P4339367614867153650.Spec : Prop :=
  ∀ n, (P4339367614867153650.a n : ℤ) = A048591 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4339367614867153650.correct : P4339367614867153650.Spec := by
  sequence_tactic Tactics.keepers_merged [A048591] [A048591.P4339367614867153650.f1, A048591.P4339367614867153650.a, A048591.P8521668911290940379.a] []

end A048591

/-! ## A048591.P3225279507682735179

`record[a(n-1)+a(n-3)-4]` with `a(0)=8, a(1)=7, a(2)=8, a(3)=10`
-/

namespace A048591.P3225279507682735179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8, 7, 8, 10] fun n f1 =>
  f1 (n - 1) + (f1 (n - 3) - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048591.P3225279507682735179

namespace A048591

/-- `record[a(n-1)+a(n-3)-4]` -/
def P3225279507682735179.Spec : Prop :=
  ∀ n, P3225279507682735179.a n = A048591 n

end A048591

/-! ## A048591.P777653403535283383

`record[a(n-1)-(4-a(n-3))]` with `a(0)=8, a(1)=7, a(2)=8, a(3)=10`
-/

namespace A048591.P777653403535283383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8, 7, 8, 10] fun n f1 =>
  f1 (n - 1) - (4 - f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048591.P777653403535283383

namespace A048591

/-- `record[a(n-1)-(4-a(n-3))]` -/
def P777653403535283383.Spec : Prop :=
  ∀ n, P777653403535283383.a n = A048591 n

end A048591

/-! ## A048591.P2743877757645734284

`A048588(n+1)`
-/

namespace A048591.P2743877757645734284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048588 (n + 1)

end

end A048591.P2743877757645734284

namespace A048591

/-- `A048588(n+1)` -/
def P2743877757645734284.Spec : Prop :=
  ∀ n, P2743877757645734284.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2743877757645734284.correct : P2743877757645734284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P2743877757645734284.a, A048591.P8521668911290940379.a] [A048588, A048588.P373400505800299805.a]

end A048591

/-! ## A048591.P6964039677931350895

`A048589(n)+1`
-/

namespace A048591.P6964039677931350895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048589 n + 1

end

end A048591.P6964039677931350895

namespace A048591

/-- `A048589(n)+1` -/
def P6964039677931350895.Spec : Prop :=
  ∀ n, P6964039677931350895.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6964039677931350895.correct : P6964039677931350895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P6964039677931350895.a, A048591.P8521668911290940379.a] [A048589, A048589.P13441729831796858036.a]

end A048591

/-! ## A048591.P2690226858555118489

`A020711(n)+3`
-/

namespace A048591.P2690226858555118489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020711 n + 3

end

end A048591.P2690226858555118489

namespace A048591

/-- `A020711(n)+3` -/
def P2690226858555118489.Spec : Prop :=
  ∀ n, P2690226858555118489.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2690226858555118489.correct : P2690226858555118489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P2690226858555118489.a, A048591.P8521668911290940379.a] [A020711, A020711.P16790827519031027951.a]

end A048591

/-! ## A048591.P6606440935304230869

`A048625(n)+4`
-/

namespace A048591.P6606440935304230869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048625 n + 4

end

end A048591.P6606440935304230869

namespace A048591

/-- `A048625(n)+4` -/
def P6606440935304230869.Spec : Prop :=
  ∀ n, P6606440935304230869.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6606440935304230869.correct : P6606440935304230869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P6606440935304230869.a, A048591.P8521668911290940379.a] [A048625, A048625.P4891212532977413926.a]

end A048591

/-! ## A048591.P17810918920411157

`A020745(n)+5`
-/

namespace A048591.P17810918920411157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020745 n + 5

end

end A048591.P17810918920411157

namespace A048591

/-- `A020745(n)+5` -/
def P17810918920411157.Spec : Prop :=
  ∀ n, P17810918920411157.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17810918920411157.correct : P17810918920411157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P17810918920411157.a, A048591.P8521668911290940379.a] [A020745, A020745.P15050310323805390845.a]

end A048591

/-! ## A048591.P11567443173815475022

`A048585(n+1)+1`
-/

namespace A048591.P11567443173815475022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048585 (n + 1) + 1

end

end A048591.P11567443173815475022

namespace A048591

/-- `A048585(n+1)+1` -/
def P11567443173815475022.Spec : Prop :=
  ∀ n, P11567443173815475022.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11567443173815475022.correct : P11567443173815475022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P11567443173815475022.a, A048591.P8521668911290940379.a] [A048585, A048585.P3093131361615934223.a]

end A048591

/-! ## A048591.P4466343554836996327

`A077868(n+2)+5`
-/

namespace A048591.P4466343554836996327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077868 (n + 2) + 5

end

end A048591.P4466343554836996327

namespace A048591

/-- `A077868(n+2)+5` -/
def P4466343554836996327.Spec : Prop :=
  ∀ n, P4466343554836996327.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4466343554836996327.correct : P4466343554836996327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P4466343554836996327.a, A048591.P8521668911290940379.a] [A077868, A077868.P7634982257760008943.a]

end A048591

/-! ## A048591.P13533336621422551857

`A068921(n+4)+4`
-/

namespace A048591.P13533336621422551857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (n + 4) + 4

end

end A048591.P13533336621422551857

namespace A048591

/-- `A068921(n+4)+4` -/
def P13533336621422551857.Spec : Prop :=
  ∀ n, P13533336621422551857.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13533336621422551857.correct : P13533336621422551857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P13533336621422551857.a, A048591.P8521668911290940379.a] [A068921, A068921.P14390823611597591154.a]

end A048591

/-! ## A048591.P3719197562921279085

`A000930(n+5)+4`
-/

namespace A048591.P3719197562921279085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (n + 5) + 4

end

end A048591.P3719197562921279085

namespace A048591

/-- `A000930(n+5)+4` -/
def P3719197562921279085.Spec : Prop :=
  ∀ n, P3719197562921279085.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3719197562921279085.correct : P3719197562921279085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P3719197562921279085.a, A048591.P8521668911290940379.a] [A000930, A000930.P1809025983395262284.a]

end A048591

/-! ## A048591.P11964632866487321314

`record[A048588(abs(1-n))]`
-/

namespace A048591.P11964632866487321314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048588 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048591.P11964632866487321314

namespace A048591

/-- `record[A048588(abs(1-n))]` -/
def P11964632866487321314.Spec : Prop :=
  ∀ n, P11964632866487321314.a n = A048591 n

end A048591

/-! ## A048591.P6481485193453853921

`A170933(n)+A164316(n)`
-/

namespace A048591.P6481485193453853921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170933 n + A164316 n

end

end A048591.P6481485193453853921

namespace A048591

/-- `A170933(n)+A164316(n)` -/
def P6481485193453853921.Spec : Prop :=
  ∀ n, P6481485193453853921.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6481485193453853921.correct : P6481485193453853921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P6481485193453853921.a, A048591.P8521668911290940379.a] [A164316, A164316.P12866514260650039071.a, A170933, A170933.P2332904652128649682.a, A000930, A000930.P1809025983395262284.a]

end A048591

/-! ## A048591.P16386377650587707234

`ratio[A048588(n)]*A048588(n)`
-/

namespace A048591.P16386377650587707234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048588 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A048588 n : ℚ)

end

end A048591.P16386377650587707234

namespace A048591

/-- `ratio[A048588(n)]*A048588(n)` -/
def P16386377650587707234.Spec : Prop :=
  ∀ n, P16386377650587707234.a n = (A048591 n : ℚ)

end A048591

/-! ## A048591.P11954154485732379081

`A170933(n+1)+A078012(n+2)`
-/

namespace A048591.P11954154485732379081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170933 (n + 1) + A078012 (n + 2)

end

end A048591.P11954154485732379081

namespace A048591

/-- `A170933(n+1)+A078012(n+2)` -/
def P11954154485732379081.Spec : Prop :=
  ∀ n, P11954154485732379081.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11954154485732379081.correct : P11954154485732379081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P11954154485732379081.a, A048591.P8521668911290940379.a] [A078012, A078012.P4969154744621373532.a, A170933, A170933.P2332904652128649682.a, A000930, A000930.P1809025983395262284.a]

end A048591

/-! ## A048591.P13269748586081884317

`A170934(n+1)+A170934(n+1)-A078012(n+1)`
-/

namespace A048591.P13269748586081884317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170934 (n + 1) + (A170934 (n + 1) - A078012 (n + 1))

end

end A048591.P13269748586081884317

namespace A048591

/-- `A170934(n+1)+A170934(n+1)-A078012(n+1)` -/
def P13269748586081884317.Spec : Prop :=
  ∀ n, P13269748586081884317.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13269748586081884317.correct : P13269748586081884317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P13269748586081884317.a, A048591.P8521668911290940379.a] [A078012, A078012.P4969154744621373532.a, A170934, A170934.P13846523480904168990.a]

end A048591

/-! ## A048591.P2450792711950421227

`Δ[A020721(n+1)]+4`
-/

namespace A048591.P2450792711950421227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020721 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A048591.P2450792711950421227

namespace A048591

/-- `Δ[A020721(n+1)]+4` -/
def P2450792711950421227.Spec : Prop :=
  ∀ n, P2450792711950421227.a n = A048591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2450792711950421227.correct : P2450792711950421227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048591] [A048591.P2450792711950421227.f1, A048591.P2450792711950421227.a, A048591.P8521668911290940379.a] [A020721, A020721.P2221786006227013851.a, A020711, A020711.P16790827519031027951.a]

end A048591

/-!
# A048592: Pisot sequence L(9,10).

The programs for A048592, the canonical program `A048592.P17357701784516629224` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048592 has offset 0).

The definition of A048592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048592.P17357701784516629224

`2*a(n-1)-a(n-2)+a(n-4)-a(n-5)` with `a(0)=9, a(1)=10, a(2)=12, a(3)=15, a(4)=19, a(5)=25`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048592

/-- `2*a(n-1)-a(n-2)+a(n-4)-a(n-5)` -/
def P17357701784516629224.Spec : Prop :=
  ∀ n, P17357701784516629224.a n = A048592 n

theorem P17357701784516629224.correct : P17357701784516629224.Spec := by
  intro n
  simp only [A048592]

end A048592

/-! ## A048592.P12369807168877653398

`ceil(a(n-1)²/a(n-2))` with `a(0)=9, a(1)=10`
-/

namespace A048592.P12369807168877653398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 10] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ)⌉

end

end A048592.P12369807168877653398

namespace A048592

/-- `ceil(a(n-1)²/a(n-2))` -/
def P12369807168877653398.Spec : Prop :=
  ∀ n, P12369807168877653398.a n = A048592 n

end A048592

/-! ## A048592.P7569992491877237215

`A048590(n)+1`
-/

namespace A048592.P7569992491877237215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048590 n + 1

end

end A048592.P7569992491877237215

namespace A048592

/-- `A048590(n)+1` -/
def P7569992491877237215.Spec : Prop :=
  ∀ n, P7569992491877237215.a n = A048592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7569992491877237215.correct : P7569992491877237215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048592] [A048592.P7569992491877237215.a, A048592.P17357701784516629224.a] [A048590, A048590.P14421473332658495931.a]

end A048592

/-! ## A048592.P8477005479256211411

`∑[record[A226517(n)]]+9`
-/

namespace A048592.P8477005479256211411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226517 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9

end

end A048592.P8477005479256211411

namespace A048592

/-- `∑[record[A226517(n)]]+9` -/
def P8477005479256211411.Spec : Prop :=
  ∀ n, P8477005479256211411.a n = A048592 n

end A048592

/-! ## A048592.P6883882315720504175

`A000079(n)-(A000225(n)-A048590(n))`
-/

namespace A048592.P6883882315720504175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A000225 n - A048590 n)

end

end A048592.P6883882315720504175

namespace A048592

/-- `A000079(n)-(A000225(n)-A048590(n))` -/
def P6883882315720504175.Spec : Prop :=
  ∀ n, P6883882315720504175.a n = A048592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6883882315720504175.correct : P6883882315720504175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048592] [A048592.P6883882315720504175.a, A048592.P17357701784516629224.a] [A000079, A000079.P10855139691139572931.a, A000225, A000225.P6535533121115206393.a, A048590, A048590.P14421473332658495931.a]

end A048592

/-! ## A048592.P2695929267815911575

`A000225(n)-(A000918(n)-A048590(n))`
-/

namespace A048592.P2695929267815911575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - (A000918 n - A048590 n)

end

end A048592.P2695929267815911575

namespace A048592

/-- `A000225(n)-(A000918(n)-A048590(n))` -/
def P2695929267815911575.Spec : Prop :=
  ∀ n, P2695929267815911575.a n = A048592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2695929267815911575.correct : P2695929267815911575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048592] [A048592.P2695929267815911575.a, A048592.P17357701784516629224.a] [A000225, A000225.P6535533121115206393.a, A000918, A000918.P14329454465793069288.a, A048590, A048590.P14421473332658495931.a]

end A048592

/-!
# A048593: Converse numbers: composite Fibonacci numbers Fib(k) that are congruent to Legendre symbol (k/5) mod k.

The programs for A048593, there is no canonical definition to state claims against.
-/

/-! ## A048593.P14193530811742073432

`A001519(A186542(n+4)^A243608(n))`
-/

namespace A048593.P14193530811742073432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (SequenceMachineLib.roundAway ((A186542 (n + 4) : ℚ) ^ (A243608 n : ℤ))).toNat

end

end A048593.P14193530811742073432

/-!
# A048594: Triangle T(n,k) = k! * Stirling1(n,k), 1<=k<=n.

The programs for A048594, the canonical program `A048594.P7867086827440616419` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048594 has offset 1).

The definition of A048594 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048594.P7867086827440616419

`(col(n)+1)*T(n-1,k-1)-row(n)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048594

/-- `(col(n)+1)*T(n-1,k-1)-row(n)*T(n-1,k)` -/
def P7867086827440616419.Spec : Prop :=
  ∀ n, P7867086827440616419.a n = A048594 (n + 1)

theorem P7867086827440616419.correct : P7867086827440616419.Spec := by
  intro n
  simp only [A048594, Nat.add_sub_cancel]

end A048594

/-! ## A048594.P4478277960496975527

`(col(n)+1)!*A008275(n+1)`
-/

namespace A048594.P4478277960496975527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n + 1) : ℤ) * A008275 (n + 1)

end

end A048594.P4478277960496975527

namespace A048594

/-- `(col(n)+1)!*A008275(n+1)` -/
def P4478277960496975527.Spec : Prop :=
  ∀ n, P4478277960496975527.a n = A048594 (n + 1)

end A048594

/-! ## A048594.P13753688784069475871

`A008275(1+n)*A166350(n+1)`
-/

namespace A048594.P13753688784069475871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008275 (1 + n) * A166350 (n + 1)

end

end A048594.P13753688784069475871

namespace A048594

/-- `A008275(1+n)*A166350(n+1)` -/
def P13753688784069475871.Spec : Prop :=
  ∀ n, P13753688784069475871.a n = A048594 (n + 1)

end A048594

/-! ## A048594.P13776518173469044993

`A140756(n+1)*A188881(n+1)`
-/

namespace A048594.P13776518173469044993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140756 (n + 1) * A188881 (n + 1)

end

end A048594.P13776518173469044993

namespace A048594

/-- `A140756(n+1)*A188881(n+1)` -/
def P13776518173469044993.Spec : Prop :=
  ∀ n, P13776518173469044993.a n = A048594 (n + 1)

end A048594

/-! ## A048594.P745568921016077712

`A002260(n+1)!*A008275(n+1)`
-/

namespace A048594.P745568921016077712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002260 (n + 1)).toNat : ℤ) * A008275 (n + 1)

end

end A048594.P745568921016077712

namespace A048594

/-- `A002260(n+1)!*A008275(n+1)` -/
def P745568921016077712.Spec : Prop :=
  ∀ n, P745568921016077712.a n = A048594 (n + 1)

end A048594

/-! ## A048594.P13362734600614648445

`A008275(n+1)/A008277(n+1)*A019538(n+1)`
-/

namespace A048594.P13362734600614648445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008275 (n + 1) : ℚ) / (A008277 (n + 1) : ℚ) * (A019538 (n + 1) : ℚ)

end

end A048594.P13362734600614648445

namespace A048594

/-- `A008275(n+1)/A008277(n+1)*A019538(n+1)` -/
def P13362734600614648445.Spec : Prop :=
  ∀ n, P13362734600614648445.a n = (A048594 (n + 1) : ℚ)

end A048594

/-! ## A048594.P15112846660426776994

`A008275(n+1)/A001263(n+1)*A089231(n+1)`
-/

namespace A048594.P15112846660426776994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008275 (n + 1) : ℚ) / (A001263 (n + 1) : ℚ) * (A089231 (n + 1) : ℚ)

end

end A048594.P15112846660426776994

namespace A048594

/-- `A008275(n+1)/A001263(n+1)*A089231(n+1)` -/
def P15112846660426776994.Spec : Prop :=
  ∀ n, P15112846660426776994.a n = (A048594 (n + 1) : ℚ)

end A048594

/-! ## A048594.P11179527917444014469

`A008275(n+1)/A147315(n)*A185421(n+1)`
-/

namespace A048594.P11179527917444014469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008275 (n + 1) : ℚ) / (A147315 n : ℚ) * (A185421 (n + 1) : ℚ)

end

end A048594.P11179527917444014469

namespace A048594

/-- `A008275(n+1)/A147315(n)*A185421(n+1)` -/
def P11179527917444014469.Spec : Prop :=
  ∀ n, P11179527917444014469.a n = (A048594 (n + 1) : ℚ)

end A048594

/-! ## A048594.P5964074133344180957

`A142473(n+1)/A119502(n)`
-/

namespace A048594.P5964074133344180957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A142473 (n + 1) : ℚ) / (A119502 n : ℚ)

end

end A048594.P5964074133344180957

namespace A048594

/-- `A142473(n+1)/A119502(n)` -/
def P5964074133344180957.Spec : Prop :=
  ∀ n, P5964074133344180957.a n = (A048594 (n + 1) : ℚ)

end A048594

/-!
# A048595: Alternative start to A002371, which is the main entry for this sequence.

The programs for A048595, there is no canonical definition to state claims against.
-/

/-! ## A048595.P11585325521228314891

`gcd(A002371(n+1), C(2, n))`
-/

namespace A048595.P11585325521228314891
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002371 (n + 1)) (Nat.choose 2 n : ℤ)

end

end A048595.P11585325521228314891

/-! ## A048595.P11472158882838887961

`gcd(A071126(n+1), A130713(n))`
-/

namespace A048595.P11472158882838887961
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071126 (n + 1)) (A130713 n)

end

end A048595.P11472158882838887961

/-! ## A048595.P9917710267647779457

`A154272(n+1)+A002371(n+1)`
-/

namespace A048595.P9917710267647779457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 1) + A002371 (n + 1)

end

end A048595.P9917710267647779457

/-! ## A048595.P13970169384276832270

`A006093(n+1)/A060370(n+1)`
-/

namespace A048595.P13970169384276832270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) : ℚ) / (A060370 (n + 1) : ℚ)

end

end A048595.P13970169384276832270

/-! ## A048595.P3622226450113403333

`(A000040(n+1)-1)/A060370(n+1)`
-/

namespace A048595.P3622226450113403333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) - 1 : ℚ) / (A060370 (n + 1) : ℚ)

end

end A048595.P3622226450113403333

/-! ## A048595.P16427373742121709857

`A002371(n+1)+C(A260671(C(2, n)), 2)`
-/

namespace A048595.P16427373742121709857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002371 (n + 1) + (Nat.choose (A260671 (Nat.choose 2 n)).toNat 2 : ℤ)

end

end A048595.P16427373742121709857

/-! ## A048595.P4000051204178771210

`A002371(n+1)+floor(A286574(n+3)²/(n+1))`
-/

namespace A048595.P4000051204178771210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002371 (n + 1) + ⌊(A286574 (n + 3) ^ 2 : ℚ) / (n + 1 : ℚ)⌋

end

end A048595.P4000051204178771210

/-! ## A048595.P8723285732707897726

`A002371(n+1)+A000007(A161872(n+2))`
-/

namespace A048595.P8723285732707897726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002371 (n + 1) + A000007 (A161872 (n + 2)).toNat

end

end A048595.P8723285732707897726

/-! ## A048595.P17667784416842521156

`eq[2, A000005(n+1)]/A060370(n+1)`
-/

namespace A048595.P17667784416842521156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / (A060370 (n + 1) : ℚ)

end

end A048595.P17667784416842521156

/-! ## A048595.P82099189001642684

`A007732(p?[xor(1, n)])`
-/

namespace A048595.P82099189001642684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007732 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A048595.P82099189001642684

/-! ## A048595.P15331824001280316057

`A028310(A002371(n+1))`
-/

namespace A048595.P15331824001280316057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A002371 (n + 1)).toNat

end

end A048595.P15331824001280316057

/-! ## A048595.P18387243456118491563

`A051626(A107620(n+1))`
-/

namespace A048595.P18387243456118491563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051626 (A107620 (n + 1)).toNat

end

end A048595.P18387243456118491563

/-!
# A048598: Partial sums of the sequence (A001097) of twin primes.

The programs for A048598, the canonical program `A048598.P1669853185609933954` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048598 has offset 1).

The definition of A048598 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048598.P1669853185609933954

`∑[A001097(1+n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A048598

/-- `∑[A001097(1+n)]` -/
def P1669853185609933954.Spec : Prop :=
  ∀ n, P1669853185609933954.a n = A048598 (n + 1)

theorem P1669853185609933954.correct : P1669853185609933954.Spec := by
  intro n
  simp only [A048598, Nat.add_sub_cancel]

end A048598

/-! ## A048598.P18163178250775909621

`∑[A278972(n+1)/2]`
-/

namespace A048598.P18163178250775909621
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278972 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P18163178250775909621

namespace A048598

/-- `∑[A278972(n+1)/2]` -/
def P18163178250775909621.Spec : Prop :=
  ∀ n, P18163178250775909621.a n = (A048598 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18163178250775909621.correct : P18163178250775909621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048598] [A048598.P18163178250775909621.f1, A048598.P18163178250775909621.a, A048598.P1669853185609933954.f1, A048598.P1669853185609933954.a] [A001097, A001097.P4407188800978097637.a, A278972, A278972.P17854840441802126541.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a]

end A048598

/-! ## A048598.P2113924444170443138

`A171688(n)+a(n-1)` with `a(0)=3`
-/

namespace A048598.P2113924444170443138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A171688 n + a (n - 1)

end

end A048598.P2113924444170443138

namespace A048598

/-- `A171688(n)+a(n-1)` -/
def P2113924444170443138.Spec : Prop :=
  ∀ n, P2113924444170443138.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P9187388299938683291

`∑[A161220(n+1)+2*(n+1)]`
-/

namespace A048598.P9187388299938683291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161220 (n + 1) + (2 * (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P9187388299938683291

namespace A048598

/-- `∑[A161220(n+1)+2*(n+1)]` -/
def P9187388299938683291.Spec : Prop :=
  ∀ n, P9187388299938683291.a n = A048598 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9187388299938683291.correct : P9187388299938683291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048598] [A048598.P9187388299938683291.f1, A048598.P9187388299938683291.a, A048598.P1669853185609933954.f1, A048598.P1669853185609933954.a] [A001097, A001097.P4407188800978097637.a, A161220, A161220.P17651123597370390187.a, A005843, A005843.P3167286115683555970.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a]

end A048598

/-! ## A048598.P16452524026229521191

`∑[record[A001097(A328397(n))]]`
-/

namespace A048598.P16452524026229521191
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (A328397 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P16452524026229521191

namespace A048598

/-- `∑[record[A001097(A328397(n))]]` -/
def P16452524026229521191.Spec : Prop :=
  ∀ n, P16452524026229521191.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P13792333847309663929

`∑[A171821(2+n)]`
-/

namespace A048598.P13792333847309663929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171821 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P13792333847309663929

namespace A048598

/-- `∑[A171821(2+n)]` -/
def P13792333847309663929.Spec : Prop :=
  ∀ n, P13792333847309663929.a n = A048598 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13792333847309663929.correct : P13792333847309663929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048598] [A048598.P13792333847309663929.f1, A048598.P13792333847309663929.a, A048598.P1669853185609933954.f1, A048598.P1669853185609933954.a] [A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a]

end A048598

/-! ## A048598.P9631244070658723289

`∑[A077800(n+2)]-2`
-/

namespace A048598.P9631244070658723289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077800 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A048598.P9631244070658723289

namespace A048598

/-- `∑[A077800(n+2)]-2` -/
def P9631244070658723289.Spec : Prop :=
  ∀ n, P9631244070658723289.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P5227375741761727116

`∑[record[A077800(A293217(n+1))]]`
-/

namespace A048598.P5227375741761727116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077800 (A293217 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P5227375741761727116

namespace A048598

/-- `∑[record[A077800(A293217(n+1))]]` -/
def P5227375741761727116.Spec : Prop :=
  ∀ n, P5227375741761727116.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P797116385620419104

`∑[record[A077800(A300827(n+1))]]`
-/

namespace A048598.P797116385620419104
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077800 (A300827 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P797116385620419104

namespace A048598

/-- `∑[record[A077800(A300827(n+1))]]` -/
def P797116385620419104.Spec : Prop :=
  ∀ n, P797116385620419104.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P14116983380616461600

`∑[A000040(A334142(n+1))]`
-/

namespace A048598.P14116983380616461600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A334142 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P14116983380616461600

namespace A048598

/-- `∑[A000040(A334142(n+1))]` -/
def P14116983380616461600.Spec : Prop :=
  ∀ n, P14116983380616461600.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P2934075603451593667

`∑[p?[A334141(n+1)]]`
-/

namespace A048598.P2934075603451593667
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334141 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P2934075603451593667

namespace A048598

/-- `∑[p?[A334141(n+1)]]` -/
def P2934075603451593667.Spec : Prop :=
  ∀ n, P2934075603451593667.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P3377034121010308102

`∑[p?[A062505(n+1)]]`
-/

namespace A048598.P3377034121010308102
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062505 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P3377034121010308102

namespace A048598

/-- `∑[p?[A062505(n+1)]]` -/
def P3377034121010308102.Spec : Prop :=
  ∀ n, P3377034121010308102.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P12246094917133275652

`∑[A006530(A278972(n+1))]`
-/

namespace A048598.P12246094917133275652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A278972 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P12246094917133275652

namespace A048598

/-- `∑[A006530(A278972(n+1))]` -/
def P12246094917133275652.Spec : Prop :=
  ∀ n, P12246094917133275652.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P2666232015252831288

`∑[p?[A062506(n+1)]]`
-/

namespace A048598.P2666232015252831288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062506 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P2666232015252831288

namespace A048598

/-- `∑[p?[A062506(n+1)]]` -/
def P2666232015252831288.Spec : Prop :=
  ∀ n, P2666232015252831288.a n = A048598 (n + 1)

end A048598

/-! ## A048598.P553253058172916396

`∑[p?[comp[A062729(n+1)]]]`
-/

namespace A048598.P553253058172916396
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062729 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P553253058172916396

namespace A048598

/-- `∑[p?[comp[A062729(n+1)]]]` -/
def P553253058172916396.Spec : Prop :=
  ∀ n, (P553253058172916396.a n : ℤ) = A048598 (n + 1)

end A048598

/-! ## A048598.P2531594576210647367

`∑[record[A284599(n+3)]]`
-/

namespace A048598.P2531594576210647367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284599 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048598.P2531594576210647367

namespace A048598

/-- `∑[record[A284599(n+3)]]` -/
def P2531594576210647367.Spec : Prop :=
  ∀ n, P2531594576210647367.a n = A048598 (n + 1)

end A048598

/-!
# A048599: Partial products of the sequence (A001097) of twin primes.

The programs for A048599, there is no canonical definition to state claims against.
-/

/-! ## A048599.P14731440930495677716

`ceil(A079164(n+1)/5)`
-/

namespace A048599.P14731440930495677716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A079164 (n + 1) : ℚ) / 5⌉

end

end A048599.P14731440930495677716

/-! ## A048599.P14621441161642785310

`∏[A171821(1+n)]/2`
-/

namespace A048599.P14621441161642785310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171821 (1 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A048599.P14621441161642785310

/-! ## A048599.P13387715324595963296

`a(n-1)*A001097(n)` with `a(0)=1`
-/

namespace A048599.P13387715324595963296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A001097 n

end

end A048599.P13387715324595963296

/-! ## A048599.P2009425558164766618

`a(n-1)*A171821(n+1)` with `a(0)=1`
-/

namespace A048599.P2009425558164766618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A171821 (n + 1)

end

end A048599.P2009425558164766618

/-! ## A048599.P12758374281051129410

`A278972(n)/2*a(n-1)` with `a(0)=1`
-/

namespace A048599.P12758374281051129410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A278972 n : ℚ) / 2 * a (n - 1)

end

end A048599.P12758374281051129410

