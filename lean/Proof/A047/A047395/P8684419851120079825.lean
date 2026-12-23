import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+floor((n+1)/3))` -/
theorem A047395.P8684419851120079825.correct : A047395.P8684419851120079825.Spec := by
  intro n
  have hf : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = (((m / 3 : ℕ) : ℤ)) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      exact_mod_cast (show (m / 3) * 3 ≤ m by omega)
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      exact_mod_cast (show m < ((m / 3) + 1) * 3 by omega)
  have ha : ∀ k : ℕ, P8684419851120079825.a k = 2 * ((k : ℤ) + (((k + 1) / 3 : ℕ) : ℤ)) := by
    intro k
    have hcast : ((k : ℚ) + 1) / 3 = (((k + 1 : ℕ) : ℚ)) / 3 := by
      push_cast
      ring
    simp only [P8684419851120079825.a, SequenceMachineLib.memo_apply]
    rw [hcast, hf (k + 1)]
  have key : ∀ n : ℕ, P2627764212287270210.a n = 2 * ((n : ℤ) + (((n + 1) / 3 : ℕ) : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · have hlen : n < ([0, 2, 6, 8] : List ℤ).length := by
          simpa using hn
        unfold P2627764212287270210.a
        rw [SequenceMachineLib.rec_of_lt _ _ hlen]
        interval_cases n <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        have hlen : ([0, 2, 6, 8] : List ℤ).length ≤ n := by
          simpa using hn4
        have hb : P2627764212287270210.a n =
            P2627764212287270210.a (n - 1) + P2627764212287270210.a (n - 3) -
              P2627764212287270210.a (n - 4) := by
          unfold P2627764212287270210.a
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (by omega : n - 1 < n), if_pos (by omega : n - 3 < n),
            if_pos (by omega : n - 4 < n)]
        rw [hb, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        have e1 : n - 1 + 1 = n := by omega
        have e2 : n - 3 + 1 = n - 2 := by omega
        have e3 : n - 4 + 1 = n - 3 := by omega
        rw [e1, e2, e3]
        have hnat : (n + 1) / 3 + (n - 3) / 3 = n / 3 + (n - 2) / 3 := by omega
        have hdivZ : (((n + 1) / 3 : ℕ) : ℤ) + (((n - 3) / 3 : ℕ) : ℤ) =
            (((n / 3 : ℕ) : ℤ)) + (((n - 2) / 3 : ℕ) : ℤ) := by
          have hcast2 := congrArg (fun x : ℕ => (x : ℤ)) hnat
          simpa only [Nat.cast_add] using hcast2
        have c1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ n)]
          simp
        have c3 : (((n - 3 : ℕ) : ℤ)) = (n : ℤ) - 3 := by
          rw [Nat.cast_sub (by omega : (3 : ℕ) ≤ n)]
          simp
        have c4 : (((n - 4 : ℕ) : ℤ)) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub (by omega : (4 : ℕ) ≤ n)]
          simp
        rw [c1, c3, c4]
        linear_combination -2 * hdivZ
  rw [ha n]
  unfold A047395
  simp only [Nat.add_sub_cancel]
  exact (key n).symm
