import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(n-(ϕ-2*or(1, n)))` -/
theorem A047239.P8014979151688459286.correct : A047239.P8014979151688459286.Spec := by
  intro n
  have hsqrt1 : (1 : ℝ) < Real.sqrt 5 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
    rwa [Real.sqrt_one] at h
  have hsqrt3 : Real.sqrt 5 < 3 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < 9)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h9] at h
  have hphi1 : (1 : ℝ) < Real.goldenRatio := by
    show (1 : ℝ) < (1 + Real.sqrt 5) / 2
    linarith
  have hphi2 : Real.goldenRatio < 2 := by
    show (1 + Real.sqrt 5) / 2 < (2 : ℝ)
    linarith
  simp only [P8014979151688459286.a, SequenceMachineLib.memo_apply]
  have hRHS : A047239 (n + 1) = (3 * (n : ℤ)) - (-1) ^ (n + 1) := by
    simp only [A047239, A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hRHS]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hlor : Nat.lor 1 (k + k) = k + k + 1 := by
      have h2 : k + k = 2 * k := by ring
      rw [h2]
      change (1 ||| (2 * k)) = 2 * k + 1
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_lor]
      | succ i =>
        have h1 : Nat.testBit 1 (i + 1) = false := by
          simp [Nat.testBit_succ]
        have h2k : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
          rw [Nat.testBit_succ, show 2 * k / 2 = k by omega]
        have h2k1 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
          rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
        simp only [Nat.testBit_lor, h1, h2k, h2k1, Bool.false_or]
    have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := by
      rw [show k + k + 1 = 2 * k + 1 by ring, pow_add, pow_mul]
      simp
    rw [hlor, hpow, Int.ceil_eq_iff]
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  · have hlor : Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
      change (1 ||| (2 * k + 1)) = 2 * k + 1
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_lor]
      | succ i =>
        have h1 : Nat.testBit 1 (i + 1) = false := by
          simp [Nat.testBit_succ]
        have h2k1 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
          rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
        simp only [Nat.testBit_lor, h1, h2k1, Bool.false_or]
    have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      simp
    rw [hlor, hpow, Int.ceil_eq_iff]
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
