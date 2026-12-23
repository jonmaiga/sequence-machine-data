import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(2^((n-1)%3))]` -/
theorem A047357.P3960493481686280786.correct : A047357.P3960493481686280786.Spec := by
  intro n
  have htmod_nat : ∀ s d : ℕ, Int.tmod (s : ℤ) (d : ℤ) = ((s % d : ℕ) : ℤ) := by
    intro s d
    simp [Int.tmod]
  have ht_formula : ∀ j : ℕ, 1 ≤ j → Int.tmod ((j : ℤ) - 1) 3 = (((j - 1) % 3 : ℕ) : ℤ) := by
    intro j hj
    have hcast : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
      rw [Nat.cast_sub hj, Nat.cast_one]
    rw [← hcast]
    simpa using htmod_nat (j - 1) 3
  have hf_mod0 : ∀ j : ℕ, 1 ≤ j → (j - 1) % 3 = 0 → P3960493481686280786.f1 j = 1 := by
    intro j hj hr
    simp only [P3960493481686280786.f1, SequenceMachineLib.memo_apply]
    rw [ht_formula j hj, hr]
    norm_num
  have hf_mod1 : ∀ j : ℕ, 1 ≤ j → (j - 1) % 3 = 1 → P3960493481686280786.f1 j = 2 := by
    intro j hj hr
    simp only [P3960493481686280786.f1, SequenceMachineLib.memo_apply]
    rw [ht_formula j hj, hr]
    norm_num
  have hf_mod2 : ∀ j : ℕ, 1 ≤ j → (j - 1) % 3 = 2 → P3960493481686280786.f1 j = 4 := by
    intro j hj hr
    simp only [P3960493481686280786.f1, SequenceMachineLib.memo_apply]
    rw [ht_formula j hj, hr]
    norm_num
  have hf_period : ∀ m : ℕ, 1 ≤ m → P3960493481686280786.f1 (m + 3) = P3960493481686280786.f1 m := by
    intro m hm
    have hmod_eq : (m + 3 - 1) % 3 = (m - 1) % 3 := by omega
    have hlt : (m - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hcases : (m - 1) % 3 = 0 ∨ (m - 1) % 3 = 1 ∨ (m - 1) % 3 = 2 := by omega
    rcases hcases with h | h | h
    · rw [hf_mod0 (m + 3) (by omega) (by rw [hmod_eq]; exact h), hf_mod0 m hm h]
    · rw [hf_mod1 (m + 3) (by omega) (by rw [hmod_eq]; exact h), hf_mod1 m hm h]
    · rw [hf_mod2 (m + 3) (by omega) (by rw [hmod_eq]; exact h), hf_mod2 m hm h]
  have hf0 : P3960493481686280786.f1 0 = 0 := by
    have ht : Int.tmod ((0 : ℤ) - 1) 3 = -1 := by decide
    simp only [P3960493481686280786.f1, SequenceMachineLib.memo_apply, Nat.cast_zero]
    rw [ht]
    norm_num
  have hf1val : P3960493481686280786.f1 1 = 1 := hf_mod0 1 (by norm_num) (by norm_num)
  have hf2val : P3960493481686280786.f1 2 = 2 := hf_mod1 2 (by norm_num) (by norm_num)
  have hf3val : P3960493481686280786.f1 3 = 4 := hf_mod2 3 (by norm_num) (by norm_num)
  have hS_def : ∀ k : ℕ, P3960493481686280786.a k = ∑ j ∈ Finset.range (k + 1), P3960493481686280786.f1 j := by
    intro k
    simp [P3960493481686280786.a]
  have hS_step : ∀ k : ℕ, 1 ≤ k → P3960493481686280786.a k = P3960493481686280786.a (k - 1) + P3960493481686280786.f1 k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hS_def (m + 1), hS_def m, Finset.sum_range_succ]
  have hS0 : P3960493481686280786.a 0 = 0 := by simp [hS_def, hf0]
  have hS1 : P3960493481686280786.a 1 = 1 := by simp [hS_step 1 (by norm_num), hS0, hf1val]
  have hS2 : P3960493481686280786.a 2 = 3 := by simp [hS_step 2 (by norm_num), hS1, hf2val]
  have hS3 : P3960493481686280786.a 3 = 7 := by simp [hS_step 3 (by norm_num), hS2, hf3val]
  have hR0 : A047357.P4875298562657142387.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047357.P4875298562657142387.a] using h
  have hR1 : A047357.P4875298562657142387.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047357.P4875298562657142387.a] using h
  have hR2 : A047357.P4875298562657142387.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047357.P4875298562657142387.a] using h
  have hR3 : A047357.P4875298562657142387.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047357.P4875298562657142387.a] using h
  have hR_step : ∀ k : ℕ, 4 ≤ k → A047357.P4875298562657142387.a k = A047357.P4875298562657142387.a (k - 1) + A047357.P4875298562657142387.a (k - 3) - A047357.P4875298562657142387.a (k - 4) := by
    intro k hk
    have hlen : ([0, 1, 3, 7] : List ℤ).length ≤ k := by simpa using hk
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) hlen
    simpa [A047357.P4875298562657142387.a, show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega] using h
  have key : ∀ k : ℕ, P3960493481686280786.a k = A047357.P4875298562657142387.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · interval_cases k <;> simp [hS0, hS1, hS2, hS3, hR0, hR1, hR2, hR3]
      · have hk : 4 ≤ k := by omega
        have ih1 := ih (k - 1) (by omega)
        have ih3 := ih (k - 3) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have hf_eq : P3960493481686280786.f1 k = P3960493481686280786.f1 (k - 3) := by
          have h := hf_period (k - 3) (by omega)
          rwa [show k - 3 + 3 = k by omega] at h
        rw [hS_step k (by omega), ih1, hR_step k hk, ← ih3, ← ih4]
        have hsub : P3960493481686280786.a (k - 3) = P3960493481686280786.a (k - 4) + P3960493481686280786.f1 (k - 3) := by
          have h := hS_step (k - 3) (by omega)
          rwa [show k - 3 - 1 = k - 4 by omega] at h
        rw [hsub, hf_eq]
        ring
  rw [key n]
  simp only [A047357, Nat.add_sub_cancel]
