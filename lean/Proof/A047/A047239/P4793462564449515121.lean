import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(3, 2*n)-(ϕ-n))` -/
theorem A047239.P4793462564449515121.correct : A047239.P4793462564449515121.Spec := by
  intro n
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 5 := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 5 by norm_num)
    simpa using h
  have hsqrt_lt : Real.sqrt 5 < 3 := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 5 by norm_num) (show (5 : ℝ) < 9 by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h9] at h
  have hphi_gt : (1 : ℝ) < Real.goldenRatio := by
    unfold Real.goldenRatio
    linarith
  have hphi_lt : Real.goldenRatio < 2 := by
    unfold Real.goldenRatio
    linarith
  have hlor_gen : ∀ m : ℕ, Nat.lor 3 m = 4 * (m / 4) + 3 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have h3 : Nat.testBit 3 0 = true := by decide
      have hr : Nat.testBit (4 * (m / 4) + 3) 0 = true := by
        simp [show (4 * (m / 4) + 3) % 2 = 1 by omega]
      simp [Nat.testBit_lor, h3, hr]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases hj0 : j = 0
      · subst hj0
        have h3 : Nat.testBit 3 (0 + 1) = true := by decide
        have hr : Nat.testBit (4 * (m / 4) + 3) (0 + 1) = true := by
          rw [Nat.testBit_succ, show (4 * (m / 4) + 3) / 2 = 2 * (m / 4) + 1 by omega]
          simp [show (2 * (m / 4) + 1) % 2 = 1 by omega]
        simp [Nat.testBit_lor, h3, hr]
      · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
        have h3 : Nat.testBit 3 ((t + 1) + 1) = false := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          simp
        have hm : Nat.testBit m ((t + 1) + 1) = Nat.testBit (m / 4) t := by
          rw [Nat.testBit_succ, Nat.testBit_succ, show m / 2 / 2 = m / 4 by omega]
        have hr : Nat.testBit (4 * (m / 4) + 3) ((t + 1) + 1) = Nat.testBit (m / 4) t := by
          rw [Nat.testBit_succ, Nat.testBit_succ, show (4 * (m / 4) + 3) / 2 / 2 = m / 4 by omega]
        simp [Nat.testBit_lor, h3, hm, hr]
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hlor : Nat.lor 3 (4 * k) = 4 * k + 3 := by
      have h := hlor_gen (4 * k)
      rw [show (4 * k) / 4 = k by omega] at h
      exact h
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ]
      have h1 : (-1 : ℤ) ^ (2 * k) = 1 := by
        rw [pow_mul]
        simp
      rw [h1]
      simp
    simp only [P4793462564449515121.a, A047239,
      A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * (2 * k) = 4 * k by ring, hlor, hpow]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hlor : Nat.lor 3 (4 * k + 2) = 4 * k + 3 := by
      have h := hlor_gen (4 * k + 2)
      rw [show (4 * k + 2) / 4 = k by omega] at h
      exact h
    have hpow : (-1 : ℤ) ^ ((2 * k + 1) + 1) = 1 := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring, pow_mul]
      simp
    simp only [P4793462564449515121.a, A047239,
      A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply]
    rw [show (2 * k + 1) + 1 - 1 = 2 * k + 1 by omega,
      show 2 * (2 * k + 1) = 4 * k + 2 by ring, hlor, hpow]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
