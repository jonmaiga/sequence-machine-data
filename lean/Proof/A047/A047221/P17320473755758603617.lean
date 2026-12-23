import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n%2)²]` with `a(0)=2, a(1)=1` -/
theorem A047221.P17320473755758603617.correct : A047221.P17320473755758603617.Spec := by
  intro n
  have hf0 : P17320473755758603617.f1 0 = 2 := by
    unfold P17320473755758603617.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [2, 1].length by simp)]
    simp
  have hf1 : P17320473755758603617.f1 1 = 1 := by
    unfold P17320473755758603617.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < [2, 1].length by simp)]
    simp
  have hf_step : ∀ n, 2 ≤ n → P17320473755758603617.f1 n = P17320473755758603617.f1 (n % 2) ^ 2 := by
    intro n hn
    have hmodn : n % 2 < n := by
      have h1 : n % 2 < 2 := Nat.mod_lt n (by norm_num)
      omega
    unfold P17320473755758603617.f1
    rw [SequenceMachineLib.rec_of_le _ _ (show [2, 1].length ≤ n from hn)]
    simp [hmodn]
  have hb0 : P6161046790502155535.a 0 = 2 := by
    unfold P6161046790502155535.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [(2 : ℤ)].length by simp)]
    simp
  have hb_step : ∀ n, 1 ≤ n → P6161046790502155535.a n = (5 * (n : ℤ)) - P6161046790502155535.a (n - 1) := by
    intro n hn
    have hlt : n - 1 < n := by omega
    unfold P6161046790502155535.a
    rw [SequenceMachineLib.rec_of_le _ _ (show [(2 : ℤ)].length ≤ n from hn)]
    simp [hlt]
  have ha0 : P17320473755758603617.a 0 = 2 := by
    simp [P17320473755758603617.a, Finset.sum_range_succ, hf0]
  have ha1 : P17320473755758603617.a 1 = 3 := by
    simp [P17320473755758603617.a, Finset.sum_range_succ, hf0, hf1]
  have hb1 : P6161046790502155535.a 1 = 3 := by
    rw [hb_step 1 (by norm_num)]
    norm_num [hb0]
  have hf_pair : ∀ m, P17320473755758603617.f1 (m + 1) + P17320473755758603617.f1 (m + 2) = 5 := by
    intro m
    by_cases hm : m = 0
    · subst hm
      have h2 : P17320473755758603617.f1 2 = 4 := by
        have hs := hf_step 2 (by norm_num)
        rw [hs]
        norm_num [hf0]
      simp [hf1, h2]
    · have h1ge : 2 ≤ m + 1 := by omega
      have h2ge : 2 ≤ m + 2 := by omega
      rw [hf_step (m + 1) h1ge, hf_step (m + 2) h2ge]
      have hlt1 : (m + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hcases : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
      rcases hcases with h | h
      · have e2 : (m + 2) % 2 = 1 := by omega
        rw [h, e2, hf0, hf1]
        norm_num
      · have e2 : (m + 2) % 2 = 0 := by omega
        rw [h, e2, hf0, hf1]
        norm_num
  have ha_step2 : ∀ m, P17320473755758603617.a (m + 2) = P17320473755758603617.a m + (P17320473755758603617.f1 (m + 1) + P17320473755758603617.f1 (m + 2)) := by
    intro m
    show P17320473755758603617.a (m + 1 + 1) = P17320473755758603617.a m + (P17320473755758603617.f1 (m + 1) + P17320473755758603617.f1 (m + 1 + 1))
    simp only [P17320473755758603617.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have hb_step2 : ∀ m, P6161046790502155535.a (m + 2) = P6161046790502155535.a m + 5 := by
    intro m
    have h1 := hb_step (m + 2) (by omega)
    have h2 := hb_step (m + 1) (by omega)
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 1 - 1 = m := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    push_cast
    ring
  have htarget : ∀ k, (P17320473755758603617.a k : ℤ) = P6161046790502155535.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rw [ha0, hb0]
          norm_num
        · rw [ha1, hb1]
          norm_num
      · have hk2 : 2 ≤ k := by omega
        have hex : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        obtain ⟨m, rfl⟩ := hex
        have ihm := ih m (by omega)
        rw [ha_step2 m, hf_pair m, hb_step2 m]
        push_cast
        rw [ihm]
  have hA : A047221 (n + 1) = P6161046790502155535.a n := by
    show P6161046790502155535.a (n + 1 - 1) = P6161046790502155535.a n
    rw [show n + 1 - 1 = n by omega]
  rw [hA]
  exact htarget n
