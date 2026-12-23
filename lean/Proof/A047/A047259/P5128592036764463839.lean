import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `((2*n)%3)!+2*n` -/
theorem A047259.P5128592036764463839.correct : A047259.P5128592036764463839.Spec := by
  have key : ∀ m : ℕ, A047259.P9768234234403488961.a m =
      Nat.factorial (2 * m % 3) + 2 * m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 3
      · have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm3 with rfl | rfl | rfl
        · simp only [A047259.P9768234234403488961.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (by decide : (0 : ℕ) < ([1, 4, 5] : List ℕ).length)]
          decide
        · simp only [A047259.P9768234234403488961.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (by decide : (1 : ℕ) < ([1, 4, 5] : List ℕ).length)]
          decide
        · simp only [A047259.P9768234234403488961.a]
          rw [SequenceMachineLib.rec_of_lt _ _
            (by decide : (2 : ℕ) < ([1, 4, 5] : List ℕ).length)]
          decide
      · have hmge : 3 ≤ m := by omega
        have hm_len : ([1, 4, 5] : List ℕ).length ≤ m := by
          show (3 : ℕ) ≤ m
          omega
        have hstep : A047259.P9768234234403488961.a m =
            A047259.P9768234234403488961.a (m - 3) + 6 := by
          show SequenceMachineLib.rec ([1, 4, 5] : List ℕ)
              (fun n a => a (n - 3) + 6) m =
            SequenceMachineLib.rec ([1, 4, 5] : List ℕ)
              (fun n a => a (n - 3) + 6) (m - 3) + 6
          rw [SequenceMachineLib.rec_of_le _ _ hm_len]
          dsimp only
          rw [if_pos (by omega : m - 3 < m)]
        rw [hstep, ih (m - 3) (by omega)]
        have hmod : 2 * (m - 3) % 3 = 2 * m % 3 := by omega
        rw [hmod]
        omega
  intro n
  have hn := key n
  simp only [P5128592036764463839.a, A047259,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hn]
