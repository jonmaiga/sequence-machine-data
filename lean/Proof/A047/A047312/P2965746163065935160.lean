import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*ceil(n/4)+n` -/
theorem A047312.P2965746163065935160.correct : A047312.P2965746163065935160.Spec := by
  intro n
  have hceil : ∀ m : ℕ, ⌈(m : ℚ) / 4⌉ = (((m + 3) / 4 : ℕ) : ℤ) := by
    intro m
    apply le_antisymm
    · rw [Int.ceil_le]
      simp only [Int.cast_natCast]
      have h1 : m ≤ 4 * ((m + 3) / 4) := by omega
      have h1q : (m : ℚ) ≤ 4 * (((m + 3) / 4 : ℕ) : ℚ) := by exact_mod_cast h1
      linarith
    · have h2 : 4 * ((m + 3) / 4) ≤ m + 3 := by omega
      have h2q : (4 : ℚ) * (((m + 3) / 4 : ℕ) : ℚ) ≤ (m : ℚ) + 3 := by exact_mod_cast h2
      have hlt : (((m + 3) / 4 : ℕ) : ℤ) - 1 < ⌈(m : ℚ) / 4⌉ := by
        rw [Int.lt_ceil]
        simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast]
        linarith
      omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ih' : ∀ m : ℕ, m < n →
        SequenceMachineLib.rec [0, 4, 5, 6, 7] (fun k a => a (k - 1) + a (k - 4) - a (k - 5)) m =
          3 * (((m + 3) / 4 : ℕ) : ℤ) + (m : ℤ) := by
      intro m hm
      have h := ih m hm
      simp only [P2965746163065935160.a, A047312, P2553062006577992457.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hceil] at h
      exact h.symm
    simp only [P2965746163065935160.a, A047312, P2553062006577992457.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hceil]
    by_cases hlt : n < 5
    · interval_cases n <;> norm_num [SequenceMachineLib.rec_of_lt]
    · have hge : 5 ≤ n := by omega
      have hlen : ([0, 4, 5, 6, 7] : List ℤ).length ≤ n := by simpa using hge
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      dsimp only
      rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
        if_pos (show n - 5 < n by omega), ih' (n - 1) (by omega), ih' (n - 4) (by omega),
        ih' (n - 5) (by omega)]
      omega
