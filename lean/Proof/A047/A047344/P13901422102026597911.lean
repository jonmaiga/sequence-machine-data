import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(4, n))+1]-3` -/
theorem A047344.P13901422102026597911.correct : A047344.P13901422102026597911.Spec := by
  intro n
  have hlog1 : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, hlog2]
    norm_num
  have hf0 : A047344.P13901422102026597911.f1 0 = 3 := by
    have hg : Nat.gcd 4 0 = 4 := by decide
    simp [A047344.P13901422102026597911.f1, hg, hlog4]
    norm_num
  have hf1 : A047344.P13901422102026597911.f1 1 = 1 := by
    have hg : Nat.gcd 4 1 = 1 := by decide
    simp [A047344.P13901422102026597911.f1, hg, hlog1]
  have hf2 : A047344.P13901422102026597911.f1 2 = 2 := by
    have hg : Nat.gcd 4 2 = 2 := by decide
    simp [A047344.P13901422102026597911.f1, hg, hlog2]
    norm_num
  have hf3 : A047344.P13901422102026597911.f1 3 = 1 := by
    have hg : Nat.gcd 4 3 = 1 := by decide
    simp [A047344.P13901422102026597911.f1, hg, hlog1]
  have hf4 : A047344.P13901422102026597911.f1 4 = 3 := by
    have hg : Nat.gcd 4 4 = 4 := by decide
    simp [A047344.P13901422102026597911.f1, hg, hlog4]
    norm_num
  have hgcdmod : ∀ j : ℕ, Nat.gcd 4 j = Nat.gcd 4 (j % 4) := by
    intro j
    rw [Nat.gcd_rec, Nat.gcd_comm]
  have hfper : ∀ j : ℕ, 4 ≤ j →
      A047344.P13901422102026597911.f1 j =
        A047344.P13901422102026597911.f1 (j - 4) := by
    intro j hj
    have hmod : j % 4 = (j - 4) % 4 := by omega
    simp only [A047344.P13901422102026597911.f1,
      SequenceMachineLib.memo_apply]
    rw [hgcdmod j, hgcdmod (j - 4), hmod]
  have ha_step : ∀ k : ℕ, 1 ≤ k →
      A047344.P13901422102026597911.a k =
        A047344.P13901422102026597911.a (k - 1) +
          A047344.P13901422102026597911.f1 k := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    simp only [A047344.P13901422102026597911.a,
      SequenceMachineLib.memo_apply, hk1]
    rw [Finset.sum_range_succ]
    ring
  have hb0 : A047344.P8669376299546858076.a 0 = 0 := by
    simp only [A047344.P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb1 : A047344.P8669376299546858076.a 1 = 1 := by
    simp only [A047344.P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb2 : A047344.P8669376299546858076.a 2 = 3 := by
    simp only [A047344.P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb3 : A047344.P8669376299546858076.a 3 = 4 := by
    simp only [A047344.P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb4 : A047344.P8669376299546858076.a 4 = 7 := by
    simp only [A047344.P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hbrec : ∀ k : ℕ, 5 ≤ k →
      A047344.P8669376299546858076.a k =
        A047344.P8669376299546858076.a (k - 1) +
          A047344.P8669376299546858076.a (k - 4) -
            A047344.P8669376299546858076.a (k - 5) := by
    intro k hk
    simp only [A047344.P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by exact hk)]
    simp [show k - 1 < k by omega, show k - 4 < k by omega,
      show k - 5 < k by omega]
  have hRHS : ∀ m : ℕ, ((A047344 (m + 1) : ℤ) : ℝ) =
      ((A047344.P8669376299546858076.a m : ℤ) : ℝ) := by
    intro m
    simp only [A047344, Nat.add_sub_cancel]
  rw [hRHS n]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn5 : n < 5
    · interval_cases n
      all_goals simp only [A047344.P13901422102026597911.a,
        SequenceMachineLib.memo_apply, Finset.sum_range_succ,
        Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4,
        hb0, hb1, hb2, hb3, hb4]
      all_goals norm_num
    · have hn5' : 5 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have ih5 := ih (n - 5) (by omega)
      have step_n := ha_step n (by omega)
      have step4 : A047344.P13901422102026597911.a (n - 4) =
          A047344.P13901422102026597911.a (n - 5) +
            A047344.P13901422102026597911.f1 (n - 4) := by
        have h := ha_step (n - 4) (by omega)
        have hsub : n - 4 - 1 = n - 5 := by omega
        rw [hsub] at h
        exact h
      have hper := hfper n (by omega)
      have hf_eq : A047344.P13901422102026597911.f1 (n - 4) =
          A047344.P13901422102026597911.a (n - 4) -
            A047344.P13901422102026597911.a (n - 5) := by
        linarith [step4]
      have hrecR : ((A047344.P8669376299546858076.a n : ℤ) : ℝ) =
          ((A047344.P8669376299546858076.a (n - 1) : ℤ) : ℝ) +
            ((A047344.P8669376299546858076.a (n - 4) : ℤ) : ℝ) -
              ((A047344.P8669376299546858076.a (n - 5) : ℤ) : ℝ) := by
        have hrec := hbrec n hn5'
        exact_mod_cast hrec
      rw [step_n, hper, hf_eq, ih1, ih4, ih5, hrecR]
      ring
