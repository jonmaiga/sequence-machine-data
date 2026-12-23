import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(3, 2*n)-ϕ+n)` -/
theorem A047239.P4085057154224735359.correct : A047239.P4085057154224735359.Spec := by
  intro n
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_low : (2 : ℝ) < Real.sqrt 5 := by
    by_contra hlt
    have hle : Real.sqrt 5 ≤ 2 := le_of_not_gt hlt
    have hprod : (0 : ℝ) ≤ (2 - Real.sqrt 5) * (2 + Real.sqrt 5) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (2 - Real.sqrt 5) * (2 + Real.sqrt 5) = 4 - (Real.sqrt 5) ^ 2 := by ring
    rw [hexp] at hprod
    linarith
  have hsqrt_high : Real.sqrt 5 < (3 : ℝ) := by
    by_contra hlt
    have hge : (3 : ℝ) ≤ Real.sqrt 5 := le_of_not_gt hlt
    have hprod : (0 : ℝ) ≤ (Real.sqrt 5 - 3) * (Real.sqrt 5 + 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (Real.sqrt 5 - 3) * (Real.sqrt 5 + 3) = (Real.sqrt 5) ^ 2 - 9 := by ring
    rw [hexp] at hprod
    linarith
  have hphi_low : (1 : ℝ) < Real.goldenRatio := by
    unfold Real.goldenRatio
    linarith
  have hphi_high : Real.goldenRatio < (2 : ℝ) := by
    unfold Real.goldenRatio
    linarith
  have hshA : ∀ k : ℕ, (4 * k) >>> 2 = k := by
    intro k
    rw [Nat.shiftRight_eq_div_pow]
    show (4 * k) / 4 = k
    omega
  have hshB : ∀ k : ℕ, (4 * k + 2) >>> 2 = k := by
    intro k
    rw [Nat.shiftRight_eq_div_pow]
    show (4 * k + 2) / 4 = k
    omega
  have hshC : ∀ k : ℕ, (4 * k + 3) >>> 2 = k := by
    intro k
    rw [Nat.shiftRight_eq_div_pow]
    show (4 * k + 3) / 4 = k
    omega
  have hlor0 : ∀ k : ℕ, Nat.lor 3 (4 * k) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    show (3 ||| 4 * k).testBit i = Nat.testBit (4 * k + 3) i
    rw [Nat.testBit_lor]
    by_cases hi : i < 2
    · interval_cases i
      · have h1 : Nat.testBit (4 * k) 0 = false := by
          have hm : (4 * k) % 2 = 0 := by omega
          simp [Nat.testBit, hm]
        have h2 : Nat.testBit (4 * k + 3) 0 = true := by
          have hm : (4 * k + 3) % 2 = 1 := by omega
          simp [Nat.testBit, hm]
        have h3 : Nat.testBit 3 0 = true := by decide
        simp [h1, h2, h3]
      · have h1 : Nat.testBit (4 * k) 1 = false := by
          have hs : (4 * k) >>> 1 = 2 * k := by
            rw [Nat.shiftRight_eq_div_pow, pow_one]
            omega
          have hm : (2 * k) % 2 = 0 := by omega
          simp [Nat.testBit, hs, hm]
        have h2 : Nat.testBit (4 * k + 3) 1 = true := by
          have hs : (4 * k + 3) >>> 1 = 2 * k + 1 := by
            rw [Nat.shiftRight_eq_div_pow, pow_one]
            omega
          have hm : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit, hs, hm]
        have h3 : Nat.testBit 3 1 = true := by decide
        simp [h1, h2, h3]
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
      have h3 : Nat.testBit 3 (t + 2) = false := by
        have hs : (3 : ℕ) >>> (t + 2) = 0 := by
          simp [Nat.shiftRight_add, add_comm t 2]
        simp [Nat.testBit, hs]
      have hA : Nat.testBit (4 * k) (t + 2) = Nat.testBit k t := by
        have hs : (4 * k) >>> (t + 2) = k >>> t := by
          rw [add_comm t 2, Nat.shiftRight_add, hshA k]
        simp [Nat.testBit, hs]
      have hC : Nat.testBit (4 * k + 3) (t + 2) = Nat.testBit k t := by
        have hs : (4 * k + 3) >>> (t + 2) = k >>> t := by
          rw [add_comm t 2, Nat.shiftRight_add, hshC k]
        simp [Nat.testBit, hs]
      simp [h3, hA, hC]
  have hlor2 : ∀ k : ℕ, Nat.lor 3 (4 * k + 2) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    show (3 ||| 4 * k + 2).testBit i = Nat.testBit (4 * k + 3) i
    rw [Nat.testBit_lor]
    by_cases hi : i < 2
    · interval_cases i
      · have h1 : Nat.testBit (4 * k + 2) 0 = false := by
          have hm : (4 * k + 2) % 2 = 0 := by omega
          simp [Nat.testBit, hm]
        have h2 : Nat.testBit (4 * k + 3) 0 = true := by
          have hm : (4 * k + 3) % 2 = 1 := by omega
          simp [Nat.testBit, hm]
        have h3 : Nat.testBit 3 0 = true := by decide
        simp [h1, h2, h3]
      · have h1 : Nat.testBit (4 * k + 2) 1 = true := by
          have hs : (4 * k + 2) >>> 1 = 2 * k + 1 := by
            rw [Nat.shiftRight_eq_div_pow, pow_one]
            omega
          have hm : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit, hs, hm]
        have h2 : Nat.testBit (4 * k + 3) 1 = true := by
          have hs : (4 * k + 3) >>> 1 = 2 * k + 1 := by
            rw [Nat.shiftRight_eq_div_pow, pow_one]
            omega
          have hm : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit, hs, hm]
        have h3 : Nat.testBit 3 1 = true := by decide
        simp [h1, h2, h3]
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
      have h3 : Nat.testBit 3 (t + 2) = false := by
        have hs : (3 : ℕ) >>> (t + 2) = 0 := by
          simp [Nat.shiftRight_add, add_comm t 2]
        simp [Nat.testBit, hs]
      have hB : Nat.testBit (4 * k + 2) (t + 2) = Nat.testBit k t := by
        have hs : (4 * k + 2) >>> (t + 2) = k >>> t := by
          rw [add_comm t 2, Nat.shiftRight_add, hshB k]
        simp [Nat.testBit, hs]
      have hC : Nat.testBit (4 * k + 3) (t + 2) = Nat.testBit k t := by
        have hs : (4 * k + 3) >>> (t + 2) = k >>> t := by
          rw [add_comm t 2, Nat.shiftRight_add, hshC k]
        simp [Nat.testBit, hs]
      simp [h3, hB, hC]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hn2 : n = 2 * k := by omega
    subst hn2
    have hlor : Nat.lor 3 (2 * (2 * k)) = 4 * k + 3 := by
      have he : 2 * (2 * k) = 4 * k := by ring
      rw [he]
      exact hlor0 k
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      simp
    simp only [P4085057154224735359.a, A047239,
      A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hlor, hpow]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
  · obtain ⟨k, hk⟩ := hn
    subst hk
    have hlor : Nat.lor 3 (2 * (2 * k + 1)) = 4 * k + 3 := by
      have he : 2 * (2 * k + 1) = 4 * k + 2 := by ring
      rw [he]
      exact hlor2 k
    have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      simp
    simp only [P4085057154224735359.a, A047239,
      A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hlor, hpow]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
