import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*round(2*n/3)+n+1` -/
theorem A047376.P9198427476105056495.correct : A047376.P9198427476105056495.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hA : ∀ k : ℕ, A047376 (k + 1) = P16363263419380333710.a k := by
      intro k
      simp [A047376]
    have ih' : ∀ m : ℕ, m < n → P9198427476105056495.a m = P16363263419380333710.a m := by
      intro m hm
      rw [← hA m]
      exact ih m hm
    have hr0 : SequenceMachineLib.roundAway (2 * (((0 : ℕ) : ℚ) / 3)) = 0 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by norm_num), Int.floor_eq_iff]
      constructor <;> norm_num
    have hr1 : SequenceMachineLib.roundAway (2 * (((1 : ℕ) : ℚ) / 3)) = 1 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by norm_num), Int.floor_eq_iff]
      constructor <;> norm_num
    have hr2 : SequenceMachineLib.roundAway (2 * (((2 : ℕ) : ℚ) / 3)) = 1 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by norm_num), Int.floor_eq_iff]
      constructor <;> norm_num
    have hr3 : SequenceMachineLib.roundAway (2 * (((3 : ℕ) : ℚ) / 3)) = 2 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by norm_num), Int.floor_eq_iff]
      constructor <;> norm_num
    have hf0 : P9198427476105056495.a 0 = 1 := by
      simp only [P9198427476105056495.a, SequenceMachineLib.memo_apply]
      rw [hr0]; norm_num
    have hf1 : P9198427476105056495.a 1 = 4 := by
      simp only [P9198427476105056495.a, SequenceMachineLib.memo_apply]
      rw [hr1]; norm_num
    have hf2 : P9198427476105056495.a 2 = 5 := by
      simp only [P9198427476105056495.a, SequenceMachineLib.memo_apply]
      rw [hr2]; norm_num
    have hf3 : P9198427476105056495.a 3 = 8 := by
      simp only [P9198427476105056495.a, SequenceMachineLib.memo_apply]
      rw [hr3]; norm_num
    have hb0 : P16363263419380333710.a 0 = 1 := by
      simp only [P16363263419380333710.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([1, 4, 5, 8] : List ℤ).length by norm_num)]; simp
    have hb1 : P16363263419380333710.a 1 = 4 := by
      simp only [P16363263419380333710.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([1, 4, 5, 8] : List ℤ).length by norm_num)]; simp
    have hb2 : P16363263419380333710.a 2 = 5 := by
      simp only [P16363263419380333710.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([1, 4, 5, 8] : List ℤ).length by norm_num)]; simp
    have hb3 : P16363263419380333710.a 3 = 8 := by
      simp only [P16363263419380333710.a]
      rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([1, 4, 5, 8] : List ℤ).length by norm_num)]; simp
    have hshift : ∀ k : ℕ, P9198427476105056495.a (k + 3) = P9198427476105056495.a k + 7 := by
      intro k
      have hround : SequenceMachineLib.roundAway (2 * (((k + 3 : ℕ) : ℚ) / 3)) = SequenceMachineLib.roundAway (2 * ((k : ℚ) / 3)) + 2 := by
        have harg : (2 : ℚ) * (((k + 3 : ℕ) : ℚ) / 3) = 2 * ((k : ℚ) / 3) + 2 := by
          push_cast; ring
        rw [harg]
        unfold SequenceMachineLib.roundAway
        rw [if_pos (show (0 : ℚ) ≤ 2 * ((k : ℚ) / 3) + 2 by positivity), if_pos (show (0 : ℚ) ≤ 2 * ((k : ℚ) / 3) by positivity)]
        have hfloor : 2 * ((k : ℚ) / 3) + 2 + 1 / 2 = (2 * ((k : ℚ) / 3) + 1 / 2) + ((2 : ℤ) : ℚ) := by
          push_cast; ring
        rw [hfloor, Int.floor_add_intCast]
      simp only [P9198427476105056495.a, SequenceMachineLib.memo_apply]
      rw [hround]
      push_cast; ring
    have hb : ∀ k : ℕ, 4 ≤ k → P16363263419380333710.a k = P16363263419380333710.a (k - 1) + P16363263419380333710.a (k - 3) - P16363263419380333710.a (k - 4) := by
      intro k hk
      simp only [P16363263419380333710.a]
      rw [SequenceMachineLib.rec_of_le _ _ (show ([1, 4, 5, 8] : List ℤ).length ≤ k by simpa using hk)]; simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
    by_cases hn : n < 4
    · interval_cases n
      · rw [hf0, hA 0, hb0]
      · rw [hf1, hA 1, hb1]
      · rw [hf2, hA 2, hb2]
      · rw [hf3, hA 3, hb3]
    · have hex : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨m, rfl⟩ := hex
      rw [hA (m + 4)]
      have hrec := hb (m + 4) (by omega)
      have e1 : m + 4 - 1 = m + 3 := by omega
      have e3 : m + 4 - 3 = m + 1 := by omega
      have e4 : m + 4 - 4 = m := by omega
      rw [e1, e3, e4] at hrec
      rw [hrec, ← ih' (m + 3) (by omega), ← ih' (m + 1) (by omega), ← ih' m (by omega)]
      have hs1 := hshift (m + 1)
      have es1 : m + 1 + 3 = m + 4 := by omega
      rw [es1] at hs1
      rw [hs1, hshift m]
      ring
