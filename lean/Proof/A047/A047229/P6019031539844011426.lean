import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(3*(n+1)-3-cos((n+1)*π/2))/2` -/
theorem A047229.P6019031539844011426.correct : A047229.P6019031539844011426.Spec := by
  intro n
  have hclaim : ∀ k, ((A047229.P14164567933214653390.a k : ℤ) : ℝ) = (3 * (k : ℝ) - Real.cos (((k : ℝ) + 1) * Real.pi / 2)) / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hcos2pi : Real.cos (2 * Real.pi) = 1 := by
        have htwo : (2 : ℝ) * Real.pi = Real.pi + Real.pi := by ring
        rw [htwo, Real.cos_add, Real.cos_pi, Real.sin_pi]
        norm_num
      have hsin2pi : Real.sin (2 * Real.pi) = 0 := by
        have htwo : (2 : ℝ) * Real.pi = Real.pi + Real.pi := by ring
        rw [htwo, Real.sin_add, Real.sin_pi, Real.cos_pi]
        norm_num
      have hper : ∀ x : ℝ, Real.cos (x - 2 * Real.pi) = Real.cos x := by
        intro x
        rw [Real.cos_sub, hcos2pi, hsin2pi]
        simp
      by_cases hk : k < 5
      · interval_cases k
        · have hb : A047229.P14164567933214653390.a 0 = 0 := by
            simpa [A047229.P14164567933214653390.a] using @SequenceMachineLib.rec_of_lt ℤ _ [0, 2, 3, 4, 6] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
          rw [hb]
          have hangle : (((0 : ℕ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 := by push_cast; ring
          rw [hangle, Real.cos_pi_div_two]
          norm_num
        · have hb : A047229.P14164567933214653390.a 1 = 2 := by
            simpa [A047229.P14164567933214653390.a] using @SequenceMachineLib.rec_of_lt ℤ _ [0, 2, 3, 4, 6] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
          rw [hb]
          have hangle : (((1 : ℕ) : ℝ) + 1) * Real.pi / 2 = Real.pi := by push_cast; ring
          rw [hangle, Real.cos_pi]
          norm_num
        · have hb : A047229.P14164567933214653390.a 2 = 3 := by
            simpa [A047229.P14164567933214653390.a] using @SequenceMachineLib.rec_of_lt ℤ _ [0, 2, 3, 4, 6] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
          rw [hb]
          have hangle : (((2 : ℕ) : ℝ) + 1) * Real.pi / 2 = Real.pi + Real.pi / 2 := by push_cast; ring
          rw [hangle, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
          norm_num
        · have hb : A047229.P14164567933214653390.a 3 = 4 := by
            simpa [A047229.P14164567933214653390.a] using @SequenceMachineLib.rec_of_lt ℤ _ [0, 2, 3, 4, 6] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
          rw [hb]
          have hangle : (((3 : ℕ) : ℝ) + 1) * Real.pi / 2 = 2 * Real.pi := by push_cast; ring
          rw [hangle, hcos2pi]
          norm_num
        · have hb : A047229.P14164567933214653390.a 4 = 6 := by
            simpa [A047229.P14164567933214653390.a] using @SequenceMachineLib.rec_of_lt ℤ _ [0, 2, 3, 4, 6] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
          rw [hb]
          have hangle : (((4 : ℕ) : ℝ) + 1) * Real.pi / 2 = 2 * Real.pi + Real.pi / 2 := by push_cast; ring
          rw [hangle, Real.cos_add, hcos2pi, hsin2pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
          norm_num
      · have hk5 : 5 ≤ k := by omega
        have hrec : A047229.P14164567933214653390.a k = A047229.P14164567933214653390.a (k - 1) + A047229.P14164567933214653390.a (k - 4) - A047229.P14164567933214653390.a (k - 5) := by
          have h := @SequenceMachineLib.rec_of_le ℤ _ [0, 2, 3, 4, 6] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk5)
          have h1 : k - 1 < k := by omega
          have h4 : k - 4 < k := by omega
          have h5 : k - 5 < k := by omega
          simpa [A047229.P14164567933214653390.a, h1, h4, h5] using h
        have hcast : ((A047229.P14164567933214653390.a k : ℤ) : ℝ) = ((A047229.P14164567933214653390.a (k - 1) : ℤ) : ℝ) + ((A047229.P14164567933214653390.a (k - 4) : ℤ) : ℝ) - ((A047229.P14164567933214653390.a (k - 5) : ℤ) : ℝ) := by
          rw [hrec]
          push_cast
          ring
        have ih1 := ih (k - 1) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have ih5 := ih (k - 5) (by omega)
        have e1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          simp
        have e4 : (((k - 4 : ℕ) : ℝ)) = (k : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega : 4 ≤ k)]
          simp
        have e5 : (((k - 5 : ℕ) : ℝ)) = (k : ℝ) - 5 := by
          rw [Nat.cast_sub (by omega : 5 ≤ k)]
          simp
        have hc4 : Real.cos ((((k : ℝ) - 4) + 1) * Real.pi / 2) = Real.cos (((k : ℝ) + 1) * Real.pi / 2) := by
          have heq : (((k : ℝ) - 4) + 1) * Real.pi / 2 = (((k : ℝ) + 1) * Real.pi / 2) - 2 * Real.pi := by ring
          rw [heq]
          exact hper _
        have hc5 : Real.cos ((((k : ℝ) - 5) + 1) * Real.pi / 2) = Real.cos ((((k : ℝ) - 1) + 1) * Real.pi / 2) := by
          have heq : (((k : ℝ) - 5) + 1) * Real.pi / 2 = ((((k : ℝ) - 1) + 1) * Real.pi / 2) - 2 * Real.pi := by ring
          rw [heq]
          exact hper _
        rw [hcast, ih1, ih4, ih5, e1, e4, e5, hc4, hc5]
        ring
  have hL : P6019031539844011426.a n = (((3 * (n + 1) : ℤ) - 3 : ℝ) - Real.cos ((n + 1 : ℝ) * Real.pi / 2)) / 2 := rfl
  have hR : A047229 (n + 1) = A047229.P14164567933214653390.a n := by simp [A047229]
  rw [hL, hR, hclaim n]
  push_cast
  ring
