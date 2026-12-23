import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-1-2*cos(2*(n+1)*π/3))/3` -/
theorem A047261.P8120697783039213039.correct : A047261.P8120697783039213039.Spec := by
  intro n
  have key : ∀ n, P8120697783039213039.a n = (P2974273248751901373.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have hb : P2974273248751901373.a 0 = 2 := by
            simpa [P2974273248751901373.a] using
              SequenceMachineLib.rec_of_lt (([2, 4, 5, 8] : List ℤ))
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
          have hc : ∀ θ : ℝ, θ = 2 * Real.pi / 3 → Real.cos θ = -1 / 2 := by
            intro θ hθ
            rw [hθ]
            have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
            rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
            norm_num
          simp only [P8120697783039213039.a, SequenceMachineLib.memo_apply]
          rw [hc _ (by push_cast; ring), hb]
          norm_num
        · have hb : P2974273248751901373.a 1 = 4 := by
            simpa [P2974273248751901373.a] using
              SequenceMachineLib.rec_of_lt (([2, 4, 5, 8] : List ℤ))
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
          have hc : ∀ θ : ℝ, θ = 4 * Real.pi / 3 → Real.cos θ = -1 / 2 := by
            intro θ hθ
            rw [hθ]
            have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
            rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
            norm_num
          simp only [P8120697783039213039.a, SequenceMachineLib.memo_apply]
          rw [hc _ (by push_cast; ring), hb]
          norm_num
        · have hb : P2974273248751901373.a 2 = 5 := by
            simpa [P2974273248751901373.a] using
              SequenceMachineLib.rec_of_lt (([2, 4, 5, 8] : List ℤ))
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
          have hc : ∀ θ : ℝ, θ = 2 * Real.pi → Real.cos θ = 1 := by
            intro θ hθ
            rw [hθ]
            exact Real.cos_two_pi
          simp only [P8120697783039213039.a, SequenceMachineLib.memo_apply]
          rw [hc _ (by push_cast; ring), hb]
          norm_num
        · have hb : P2974273248751901373.a 3 = 8 := by
            simpa [P2974273248751901373.a] using
              SequenceMachineLib.rec_of_lt (([2, 4, 5, 8] : List ℤ))
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
          have hc : ∀ θ : ℝ, θ = 8 * Real.pi / 3 → Real.cos θ = -1 / 2 := by
            intro θ hθ
            rw [hθ]
            have e : 8 * Real.pi / 3 = (Real.pi - Real.pi / 3) + 2 * Real.pi := by ring
            rw [e, Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
            norm_num
          simp only [P8120697783039213039.a, SequenceMachineLib.memo_apply]
          rw [hc _ (by push_cast; ring), hb]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hb : P2974273248751901373.a (m + 4) =
            P2974273248751901373.a (m + 3) + P2974273248751901373.a (m + 1) -
              P2974273248751901373.a m := by
          have h := SequenceMachineLib.rec_of_le (([2, 4, 5, 8] : List ℤ))
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
            (by show 4 ≤ m + 4; omega)
          simpa [P2974273248751901373.a,
            show m + 4 - 1 = m + 3 by omega,
            show m + 4 - 3 = m + 1 by omega,
            show m + 4 - 4 = m by omega,
            show m + 3 < m + 4 by omega,
            show m + 1 < m + 4 by omega,
            show m < m + 4 by omega] using h
        simp only [P8120697783039213039.a, SequenceMachineLib.memo_apply]
        rw [hb]
        push_cast
        rw [← ih (m + 3) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega)]
        simp only [P8120697783039213039.a, SequenceMachineLib.memo_apply]
        push_cast
        have hp1 : Real.cos (2 * ((m : ℝ) + 4 + 1) * Real.pi / 3) =
            Real.cos (2 * ((m : ℝ) + 1 + 1) * Real.pi / 3) := by
          rw [show 2 * ((m : ℝ) + 4 + 1) * Real.pi / 3 =
              2 * ((m : ℝ) + 1 + 1) * Real.pi / 3 + 2 * Real.pi by ring,
            Real.cos_add_two_pi]
        have hp2 : Real.cos (2 * ((m : ℝ) + 3 + 1) * Real.pi / 3) =
            Real.cos (2 * ((m : ℝ) + 1) * Real.pi / 3) := by
          rw [show 2 * ((m : ℝ) + 3 + 1) * Real.pi / 3 =
              2 * ((m : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi by ring,
            Real.cos_add_two_pi]
        first
          | (rw [hp1, hp2]; ring)
          | linear_combination (-2 / 3 : ℝ) * hp1 + (2 / 3 : ℝ) * hp2
  simpa [A047261] using key n
