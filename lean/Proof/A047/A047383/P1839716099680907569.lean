import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^and(1, n)]+2*n` -/
theorem A047383.P1839716099680907569.correct : A047383.P1839716099680907569.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047383 (m + 1) = ⌈(7 * (m : ℚ) + 2) / 2⌉ := by
    intro m
    simp [A047383, A047383.P13166064916328592741.a]
  have key : ∀ n : ℕ, (P1839716099680907569.a n : ℤ) = ⌈(7 * (n : ℚ) + 2) / 2⌉ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · norm_num [P1839716099680907569.a, P1839716099680907569.f1, Finset.sum_range_succ]
      · norm_num [P1839716099680907569.a, P1839716099680907569.f1, Finset.sum_range_succ]
      · show (P1839716099680907569.a (n + 2) : ℤ) = ⌈(7 * ((n + 2 : ℕ) : ℚ) + 2) / 2⌉
        have ih' := ih n (by omega)
        have ha_succ : ∀ m : ℕ, P1839716099680907569.a (m + 1) = P1839716099680907569.a m + P1839716099680907569.f1 (m + 1) + 2 := by
          intro m
          simp only [P1839716099680907569.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
          ring
        have hsum : P1839716099680907569.f1 (n + 1) + P1839716099680907569.f1 (n + 2) = 3 := by
          simp only [P1839716099680907569.f1, SequenceMachineLib.memo_apply]
          have h1 : Nat.land 1 (n + 1) = (n + 1) % 2 := by
            show ((1 &&& (n + 1)) : ℕ) = (n + 1) % 2
            simp
          have h2 : Nat.land 1 (n + 2) = (n + 2) % 2 := by
            show ((1 &&& (n + 2)) : ℕ) = (n + 2) % 2
            simp
          rw [h1, h2]
          have hc : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by omega
          rcases hc with hc | hc
          · have hc2 : (n + 2) % 2 = 1 := by omega
            rw [hc, hc2]
            norm_num
          · have hc2 : (n + 2) % 2 = 0 := by omega
            rw [hc, hc2]
            norm_num
        have ha : P1839716099680907569.a (n + 2) = P1839716099680907569.a n + 7 := by
          have s1 : P1839716099680907569.a (n + 1) = P1839716099680907569.a n + P1839716099680907569.f1 (n + 1) + 2 := ha_succ n
          have s2 : P1839716099680907569.a (n + 2) = P1839716099680907569.a (n + 1) + P1839716099680907569.f1 (n + 2) + 2 := ha_succ (n + 1)
          omega
        have hceil : ⌈(7 * ((n + 2 : ℕ) : ℚ) + 2) / 2⌉ = ⌈(7 * (n : ℚ) + 2) / 2⌉ + 7 := by
          have h : (7 * ((n + 2 : ℕ) : ℚ) + 2) / 2 = (7 * (n : ℚ) + 2) / 2 + 7 := by
            push_cast
            ring
          rw [h]
          apply le_antisymm
          · apply Int.ceil_le.mpr
            push_cast
            have hx := Int.le_ceil ((7 * (n : ℚ) + 2) / 2)
            linarith
          · have hx2 : ⌈(7 * (n : ℚ) + 2) / 2⌉ ≤ ⌈(7 * (n : ℚ) + 2) / 2 + 7⌉ - 7 := by
              apply Int.ceil_le.mpr
              push_cast
              have hx := Int.le_ceil ((7 * (n : ℚ) + 2) / 2 + 7)
              linarith
            omega
        rw [ha, hceil]
        push_cast
        rw [ih']
  rw [hA n]
  exact key n
