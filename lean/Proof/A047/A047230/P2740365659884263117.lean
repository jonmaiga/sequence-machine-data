import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5^and(1, n+1)]-2` -/
theorem A047230.P2740365659884263117.correct : A047230.P2740365659884263117.Spec := by
  intro n
  have hb0 : A047230.P12586353145580073766.a 0 = 3 := by
    simp only [A047230.P12586353145580073766.a]
    rw [SequenceMachineLib.rec_of_lt [3] _ (show (0 : ℕ) < ([3] : List ℤ).length by simp)]
    simp
  have hb_succ : ∀ k : ℕ, A047230.P12586353145580073766.a (k + 1)
      = 6 * (k : ℤ) + 7 - A047230.P12586353145580073766.a k := by
    intro k
    have hlen : ([3] : List ℤ).length ≤ k + 1 := by simp
    simp only [A047230.P12586353145580073766.a]
    rw [SequenceMachineLib.rec_of_le [3] _ hlen]
    dsimp only
    simp only [Nat.add_sub_cancel, if_pos (show k < k + 1 by omega)]
    push_cast
    ring
  have hf1 : ∀ m : ℕ, P2740365659884263117.f1 m = 5 ^ ((m + 1) % 2) := by
    intro m
    simp [P2740365659884263117.f1]
  have ha_succ : ∀ k : ℕ, P2740365659884263117.a (k + 1)
      = P2740365659884263117.a k + (P2740365659884263117.f1 (k + 1) : ℤ) := by
    intro k
    simp only [P2740365659884263117.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have hS : ∀ m : ℕ, P2740365659884263117.a m
      = if m % 2 = 0 then 3 * (m : ℤ) + 3 else 3 * (m : ℤ) + 1 := by
    intro m
    induction m with
    | zero =>
      simp [P2740365659884263117.a, P2740365659884263117.f1]
    | succ k ih =>
      rw [ha_succ k, ih]
      by_cases hk : k % 2 = 0
      · have hf : P2740365659884263117.f1 (k + 1) = 1 := by
          rw [hf1 (k + 1), show (k + 1 + 1) % 2 = 0 by omega]
          norm_num
        rw [if_pos hk, if_neg (show ¬ (k + 1) % 2 = 0 by omega), hf]
        push_cast
        ring
      · have hf : P2740365659884263117.f1 (k + 1) = 5 := by
          rw [hf1 (k + 1), show (k + 1 + 1) % 2 = 1 by omega]
          norm_num
        rw [if_neg hk, if_pos (show (k + 1) % 2 = 0 by omega), hf]
        push_cast
        ring
  have hB : ∀ m : ℕ, A047230.P12586353145580073766.a m
      = if m % 2 = 0 then 3 * (m : ℤ) + 3 else 3 * (m : ℤ) + 1 := by
    intro m
    induction m with
    | zero =>
      rw [hb0]
      simp
    | succ k ih =>
      rw [hb_succ k, ih]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, if_neg (show ¬ (k + 1) % 2 = 0 by omega)]
        push_cast
        ring
      · rw [if_neg hk, if_pos (show (k + 1) % 2 = 0 by omega)]
        push_cast
        ring
  have hA : A047230 (n + 1) = A047230.P12586353145580073766.a n := by
    simp only [A047230, Nat.add_sub_cancel]
  rw [hA, hS n, hB n]
