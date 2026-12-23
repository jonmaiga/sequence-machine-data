import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(7*(n+1)/2)-(-1)^(n+1)` -/
theorem A047288.P9671397830549908239.correct : A047288.P9671397830549908239.Spec := by
  have hb : ∀ m : ℕ, 1 ≤ m →
      P5430313875407042524.a m = (7 * (m + 1) : ℤ) - P5430313875407042524.a (m - 1) - 4 := by
    intro m hm
    have hlen : ([4] : List ℤ).length ≤ m := by simpa using hm
    have hm1 : m - 1 < m := by omega
    simp only [P5430313875407042524.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hm1]
  have hb0 : P5430313875407042524.a 0 = 4 := by
    have hlen0 : (0 : ℕ) < ([4] : List ℤ).length := by simp
    simp only [P5430313875407042524.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen0]
    simp
  have hb1 : P5430313875407042524.a 1 = 6 := by
    have h1 := hb 1 (by omega)
    norm_num [hb0] at h1
    exact h1
  have hc0 : P9671397830549908239.a 0 = 4 := by
    norm_num [P9671397830549908239.a]
  have hc1 : P9671397830549908239.a 1 = 6 := by
    norm_num [P9671397830549908239.a]
  have key : ∀ n : ℕ,
      P9671397830549908239.a n = P5430313875407042524.a n ∧
      P9671397830549908239.a (n + 1) = P5430313875407042524.a (n + 1) := by
    intro n
    induction n with
    | zero =>
        constructor
        · show P9671397830549908239.a 0 = P5430313875407042524.a 0
          rw [hc0, hb0]
        · show P9671397830549908239.a 1 = P5430313875407042524.a 1
          rw [hc1, hb1]
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        show P9671397830549908239.a (n + 2) = P5430313875407042524.a (n + 2)
        have hb_step : P5430313875407042524.a (n + 2) = P5430313875407042524.a n + 7 := by
          have h1 := hb (n + 1) (by omega)
          have h2 := hb (n + 2) (by omega)
          have e1 : n + 1 - 1 = n := by omega
          have e2 : n + 2 - 1 = n + 1 := by omega
          simp only [e1, e2] at h1 h2
          push_cast at h1 h2
          omega
        have hc : P9671397830549908239.a (n + 2) = P9671397830549908239.a n + 7 := by
          simp only [P9671397830549908239.a, SequenceMachineLib.memo_apply]
          push_cast
          have harg : (7 * ((n : ℚ) + 2 + 1) / 2) =
              (7 * ((n : ℚ) + 1) / 2) + ((7 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [harg, Int.floor_add_intCast]
          have hpow : (-1 : ℤ) ^ (n + 2 + 1) = (-1) ^ (n + 1) := by
            have hp2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
            rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add, hp2, mul_one]
          rw [hpow]
          ring
        rw [hc, hb_step, ih.1]
  intro n
  simpa [A047288] using (key n).1
