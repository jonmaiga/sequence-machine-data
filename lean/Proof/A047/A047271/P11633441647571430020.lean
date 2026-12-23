import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(n^4)%3+2*n` -/
theorem A047271.P11633441647571430020.correct : A047271.P11633441647571430020.Spec := by
  have hmain : ∀ n : ℕ, P4758711387469422698.a n = ((n ^ 4 % 3 + 2 * n : ℕ) : ℤ) := by
    have ha0 : P4758711387469422698.a 0 = (0 : ℤ) := by
      unfold P4758711387469422698.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num : (0 : ℕ) < ([(0 : ℤ), 3, 5, 6] : List ℤ).length)]; simp
    have ha1 : P4758711387469422698.a 1 = (3 : ℤ) := by
      unfold P4758711387469422698.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num : (1 : ℕ) < ([(0 : ℤ), 3, 5, 6] : List ℤ).length)]; simp
    have ha2 : P4758711387469422698.a 2 = (5 : ℤ) := by
      unfold P4758711387469422698.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num : (2 : ℕ) < ([(0 : ℤ), 3, 5, 6] : List ℤ).length)]; simp
    have ha3 : P4758711387469422698.a 3 = (6 : ℤ) := by
      unfold P4758711387469422698.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num : (3 : ℕ) < ([(0 : ℤ), 3, 5, 6] : List ℤ).length)]; simp
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [ha0]; norm_num
        · rw [ha1]; norm_num
        · rw [ha2]; norm_num
        · rw [ha3]; norm_num
      · push_neg at hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
        have hstep : P4758711387469422698.a (k + 4) = P4758711387469422698.a (k + 3) + P4758711387469422698.a (k + 1) - P4758711387469422698.a k := by
          have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k + 4) (Nat.le_add_left 4 k)
          dsimp only at h
          rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega] at h
          rw [if_pos (show k + 3 < k + 4 by omega), if_pos (show k + 1 < k + 4 by omega), if_pos (show k < k + 4 by omega)] at h
          exact h
        rw [hstep, IH (k + 3) (by omega), IH (k + 1) (by omega), IH k (by omega)]
        have hkmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
          have hlt := Nat.mod_lt k (by norm_num : (0 : ℕ) < 3)
          omega
        rcases hkmod with hk | hk | hk
        · have h1 : (k + 1) % 3 = 1 := by omega
          have h3 : (k + 3) % 3 = 0 := by omega
          have h4 : (k + 4) % 3 = 1 := by omega
          have r0 : k ^ 4 % 3 = 0 := by simp [Nat.pow_mod, hk]
          have r1 : (k + 1) ^ 4 % 3 = 1 := by simp [Nat.pow_mod, h1]
          have r3 : (k + 3) ^ 4 % 3 = 0 := by simp [Nat.pow_mod, h3]
          have r4 : (k + 4) ^ 4 % 3 = 1 := by simp [Nat.pow_mod, h4]
          rw [r0, r1, r3, r4]; push_cast; ring
        · have h1 : (k + 1) % 3 = 2 := by omega
          have h3 : (k + 3) % 3 = 1 := by omega
          have h4 : (k + 4) % 3 = 2 := by omega
          have r0 : k ^ 4 % 3 = 1 := by simp [Nat.pow_mod, hk]
          have r1 : (k + 1) ^ 4 % 3 = 1 := by simp [Nat.pow_mod, h1]
          have r3 : (k + 3) ^ 4 % 3 = 1 := by simp [Nat.pow_mod, h3]
          have r4 : (k + 4) ^ 4 % 3 = 1 := by simp [Nat.pow_mod, h4]
          rw [r0, r1, r3, r4]; push_cast; ring
        · have h1 : (k + 1) % 3 = 0 := by omega
          have h3 : (k + 3) % 3 = 2 := by omega
          have h4 : (k + 4) % 3 = 0 := by omega
          have r0 : k ^ 4 % 3 = 1 := by simp [Nat.pow_mod, hk]
          have r1 : (k + 1) ^ 4 % 3 = 0 := by simp [Nat.pow_mod, h1]
          have r3 : (k + 3) ^ 4 % 3 = 1 := by simp [Nat.pow_mod, h3]
          have r4 : (k + 4) ^ 4 % 3 = 0 := by simp [Nat.pow_mod, h4]
          rw [r0, r1, r3, r4]; push_cast; ring
  intro n
  show ((n ^ 4 % 3 + 2 * n : ℕ) : ℤ) = P4758711387469422698.a n
  exact (hmain n).symm
