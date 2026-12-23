import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(2*n, (n^8)%3)` -/
theorem A047271.P16929591291999435377.correct : A047271.P16929591291999435377.Spec := by
  intro n
  have keyN : ∀ k : ℕ, Nat.xor (2 * k) (k ^ 8 % 3) = 2 * k + (if k % 3 = 0 then 0 else 1) := by
    intro k
    have hpow : k ^ 8 % 3 = if k % 3 = 0 then 0 else 1 := by
      have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
        have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
        omega
      rw [Nat.pow_mod]
      rcases h3 with h | h | h <;> rw [h] <;> norm_num
    rw [hpow]
    split_ifs with hk
    · simp
    · have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have m1 : (2 * k) % 2 = 0 := by omega
      have m2 : (2 * k + 1) % 2 = 1 := by omega
      first
        | omega
        | (simp <;> done)
        | (apply Nat.eq_of_testBit_eq; intro i; cases i <;> simp [d1, d2, m1, m2] <;> done)
  simp only [P16929591291999435377.a, A047271, A047271.P4758711387469422698.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  refine Nat.strong_induction_on n fun n ih => ?_
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [keyN, SequenceMachineLib.rec_of_lt] <;> simp [keyN, SequenceMachineLib.rec_of_lt]
  · have hn4 : 4 ≤ n := by omega
    have hlen : ([0, 3, 5, 6] : List ℤ).length ≤ n := hn4
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only []
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
    rw [← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
    rw [keyN n, keyN (n - 1), keyN (n - 3), keyN (n - 4)]
    have hm3 : (n - 3) % 3 = n % 3 := by omega
    have hm4 : (n - 4) % 3 = (n - 1) % 3 := by omega
    rw [hm3, hm4]
    have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have e4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    push_cast
    rw [e1, e3, e4]
    ring
