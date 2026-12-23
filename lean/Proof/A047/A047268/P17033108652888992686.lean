import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-1-floor((n+1)%3/2)` -/
theorem A047268.P17033108652888992686.correct : A047268.P17033108652888992686.Spec := by
  intro n
  have key : ∀ k, SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
      (fun k a => a (k - 1) + a (k - 3) - a (k - 4)) k =
      (2 * (k + 1) : ℤ) - 1 - ⌊(((k + 1) % 3 : ℕ) : ℚ) / 2⌋ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk : k < 4
      · interval_cases k
        · rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([1, 2, 5, 7] : List ℤ).length by decide)] <;> simp <;> norm_num
        · rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([1, 2, 5, 7] : List ℤ).length by decide)] <;> simp <;> norm_num
        · rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([1, 2, 5, 7] : List ℤ).length by decide)] <;> simp <;> norm_num
        · rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([1, 2, 5, 7] : List ℤ).length by decide)] <;> simp <;> norm_num
      · have hk4 : 4 ≤ k := by omega
        have hlen : ([1, 2, 5, 7] : List ℤ).length ≤ k := by
          show 4 ≤ k
          exact hk4
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only []
        rw [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
          if_pos (show k - 4 < k by omega), IH (k - 1) (by omega), IH (k - 3) (by omega),
          IH (k - 4) (by omega)]
        have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
          have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
          omega
        rcases hm with hm | hm | hm
        · have a1 : (k + 1) % 3 = 1 := by omega
          have a2 : (k - 1 + 1) % 3 = 0 := by omega
          have a3 : (k - 3 + 1) % 3 = 1 := by omega
          have a4 : (k - 4 + 1) % 3 = 0 := by omega
          rw [a1, a2, a3, a4] <;> norm_num <;> omega
        · have a1 : (k + 1) % 3 = 2 := by omega
          have a2 : (k - 1 + 1) % 3 = 1 := by omega
          have a3 : (k - 3 + 1) % 3 = 2 := by omega
          have a4 : (k - 4 + 1) % 3 = 1 := by omega
          rw [a1, a2, a3, a4] <;> norm_num <;> omega
        · have a1 : (k + 1) % 3 = 0 := by omega
          have a2 : (k - 1 + 1) % 3 = 2 := by omega
          have a3 : (k - 3 + 1) % 3 = 0 := by omega
          have a4 : (k - 4 + 1) % 3 = 2 := by omega
          rw [a1, a2, a3, a4] <;> norm_num <;> omega
  have hnkey := key n
  simp only [P17033108652888992686.a, A047268, P1846918975062122750.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hnkey.symm
