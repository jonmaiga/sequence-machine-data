import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-a(a(n-4))]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=1, a(4)=1` -/
theorem A047312.P2843020332237074591.correct : A047312.P2843020332237074591.Spec := by
  intro n
  have hf0 : P2843020332237074591.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 0 (by decide)
    simpa [P2843020332237074591.f1] using h
  have hf1 : P2843020332237074591.f1 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 1 (by decide)
    simpa [P2843020332237074591.f1] using h
  have hf2 : P2843020332237074591.f1 2 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 2 (by decide)
    simpa [P2843020332237074591.f1] using h
  have hf3 : P2843020332237074591.f1 3 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 3 (by decide)
    simpa [P2843020332237074591.f1] using h
  have hf4 : P2843020332237074591.f1 4 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 4 (by decide)
    simpa [P2843020332237074591.f1] using h
  have hb0 : A047312.P2553062006577992457.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hb1 : A047312.P2553062006577992457.a 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hb2 : A047312.P2553062006577992457.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hb3 : A047312.P2553062006577992457.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hb4 : A047312.P2553062006577992457.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k → A047312.P2553062006577992457.a k = A047312.P2553062006577992457.a (k - 1) + A047312.P2553062006577992457.a (k - 4) - A047312.P2553062006577992457.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk)
    simpa [A047312.P2553062006577992457.a, show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega] using h
  have hf_formula : ∀ k : ℕ, P2843020332237074591.f1 k = if k = 0 then (0 : ℤ) else if k % 4 = 1 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk5 : k < 5
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · simp [hf0]
        · simp [hf1]
        · simp [hf2]
        · simp [hf3]
        · simp [hf4]
      · have hk : 5 ≤ k := by omega
        have hk4lt : k - 4 < k := by omega
        have hkm4 := ih (k - 4) hk4lt
        have hraw := @SequenceMachineLib.rec_of_le ℤ _ ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) k (by simpa using hk)
        by_cases hcase : k % 4 = 1
        · have hkm4mod : (k - 4) % 4 = 1 := by omega
          have hkm4ne : k - 4 ≠ 0 := by omega
          have hval : P2843020332237074591.f1 (k - 4) = 4 := by
            rw [hkm4]
            simp [hkm4ne, hkm4mod]
          have hval_rec : SequenceMachineLib.rec ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) (k - 4) = 4 := hval
          have hf4_rec : SequenceMachineLib.rec ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 4 = 1 := hf4
          have hgoal : P2843020332237074591.f1 k = 4 := by
            simpa [P2843020332237074591.f1, hk4lt, hval, hval_rec, hf4, hf4_rec, show (4 : ℕ) < k by omega] using hraw
          rw [hgoal]
          simp [show k ≠ 0 by omega, hcase]
        · have hkm4mod : ¬ ((k - 4) % 4 = 1) := by omega
          have hkm4ne : k - 4 ≠ 0 := by omega
          have hval : P2843020332237074591.f1 (k - 4) = 1 := by
            rw [hkm4]
            simp [hkm4ne, hkm4mod]
          have hval_rec : SequenceMachineLib.rec ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) (k - 4) = 1 := hval
          have hf1_rec : SequenceMachineLib.rec ([0, 4, 1, 1, 1] : List ℤ) (fun n f => 5 - f (f (n - 4)).toNat) 1 = 4 := hf1
          have hgoal : P2843020332237074591.f1 k = 1 := by
            simpa [P2843020332237074591.f1, hk4lt, hval, hval_rec, hf1, hf1_rec, show (1 : ℕ) < k by omega] using hraw
          rw [hgoal]
          simp [show k ≠ 0 by omega, hcase]
  have hfshift : ∀ k : ℕ, 5 ≤ k → P2843020332237074591.f1 k = P2843020332237074591.f1 (k - 4) := by
    intro k hk
    rw [hf_formula k, hf_formula (k - 4)]
    by_cases hmod : k % 4 = 1
    · have hmod2 : (k - 4) % 4 = 1 := by omega
      simp [show k ≠ 0 by omega, show k - 4 ≠ 0 by omega, hmod, hmod2]
    · have hmod2 : ¬ ((k - 4) % 4 = 1) := by omega
      simp [show k ≠ 0 by omega, show k - 4 ≠ 0 by omega, hmod, hmod2]
  have hAsucc : ∀ k : ℕ, P2843020332237074591.a (k + 1) = P2843020332237074591.a k + P2843020332237074591.f1 (k + 1) := by
    intro k
    simp only [P2843020332237074591.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hdiff : ∀ m : ℕ, 1 ≤ m → P2843020332237074591.a m = P2843020332237074591.a (m - 1) + P2843020332237074591.f1 m := by
    intro m hm
    have h := hAsucc (m - 1)
    rwa [show m - 1 + 1 = m by omega] at h
  have hA0 : P2843020332237074591.a 0 = 0 := by
    simp [P2843020332237074591.a, hf0]
  have hA1 : P2843020332237074591.a 1 = 4 := by
    have h := hAsucc 0
    simpa [hA0, hf1] using h
  have hA2 : P2843020332237074591.a 2 = 5 := by
    have h := hAsucc 1
    simpa [hA1, hf2] using h
  have hA3 : P2843020332237074591.a 3 = 6 := by
    have h := hAsucc 2
    simpa [hA2, hf3] using h
  have hA4 : P2843020332237074591.a 4 = 7 := by
    have h := hAsucc 3
    simpa [hA3, hf4] using h
  have heq : ∀ k : ℕ, P2843020332237074591.a k = A047312.P2553062006577992457.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk5 : k < 5
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · rw [hA0, hb0]
        · rw [hA1, hb1]
        · rw [hA2, hb2]
        · rw [hA3, hb3]
        · rw [hA4, hb4]
      · have hk : 5 ≤ k := by omega
        have hAk : P2843020332237074591.a k = P2843020332237074591.a (k - 1) + P2843020332237074591.a (k - 4) - P2843020332237074591.a (k - 5) := by
          have e1 := hdiff k (by omega)
          have e3 : P2843020332237074591.a (k - 4) = P2843020332237074591.a (k - 5) + P2843020332237074591.f1 (k - 4) := by
            have h := hdiff (k - 4) (by omega)
            rwa [show k - 4 - 1 = k - 5 by omega] at h
          have ef := hfshift k hk
          linarith
        rw [hAk, hb_rec k hk, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
  have htarget : A047312 (n + 1) = A047312.P2553062006577992457.a n := by
    simp [A047312]
  rw [htarget]
  exact heq n
