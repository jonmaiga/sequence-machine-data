import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-5-(-1)^(n+1)+2*(-1)^((n+1)*(n+2)/2))/4` -/
theorem A047260.P13311051247611347756.correct : A047260.P13311051247611347756.Spec := by
  have hpow : ∀ n : ℕ, (-1 : ℝ) ^ (((n + 1) * (n + 2) : ℚ) / 2 : ℝ) =
        (-1 : ℝ) ^ (((n + 1) * (n + 2)) / 2) := by
    intro n
    have heven : Even ((n + 1) * (n + 2)) := by
      rcases Nat.even_or_odd (n + 1) with h | h
      · exact h.mul_right _
      · have h2 : Even (n + 2) := h.add_one
        exact h2.mul_left _
    obtain ⟨t, ht⟩ := heven
    have ht2 : (n + 1) * (n + 2) = 2 * t := by omega
    have hdiv : ((n + 1) * (n + 2)) / 2 = t := by omega
    have htq : ((n : ℚ) + 1) * ((n : ℚ) + 2) = 2 * (t : ℚ) := by
      exact_mod_cast ht2
    have hq : (((n + 1) * (n + 2) : ℚ) / 2) = (t : ℚ) := by
      push_cast
      linarith [htq]
    have hexp : (((n + 1) * (n + 2) : ℚ) / 2 : ℝ) = (t : ℝ) := by
      have h2 := congrArg (fun q : ℚ => (q : ℝ)) hq
      simpa using h2
    rw [hexp]
    simp [hdiv]
  have hb0 : A047260.P13222535487743843889.a 0 = 0 := by
    unfold A047260.P13222535487743843889.a
    exact SequenceMachineLib.rec_of_lt [0, 1, 4, 5]
      (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 6) (by decide)
  have hb1 : A047260.P13222535487743843889.a 1 = 1 := by
    unfold A047260.P13222535487743843889.a
    exact SequenceMachineLib.rec_of_lt [0, 1, 4, 5]
      (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 6) (by decide)
  have hb2 : A047260.P13222535487743843889.a 2 = 4 := by
    unfold A047260.P13222535487743843889.a
    exact SequenceMachineLib.rec_of_lt [0, 1, 4, 5]
      (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 6) (by decide)
  have hb3 : A047260.P13222535487743843889.a 3 = 5 := by
    unfold A047260.P13222535487743843889.a
    exact SequenceMachineLib.rec_of_lt [0, 1, 4, 5]
      (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 6) (by decide)
  have hb_step : ∀ k : ℕ,
      A047260.P13222535487743843889.a (k + 4) =
        A047260.P13222535487743843889.a k + 6 := by
    intro k
    have hlen : ([0, 1, 4, 5] : List ℕ).length ≤ k + 4 := Nat.le_add_left 4 k
    unfold A047260.P13222535487743843889.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show k < k + 4 by omega]
  have hform_step : ∀ k : ℕ,
      A047260.P13311051247611347756.a (k + 4) =
        A047260.P13311051247611347756.a k + 6 := by
    intro k
    have hev : Even ((k + 1) * (k + 2)) := by
      rcases Nat.even_or_odd (k + 1) with h | h
      · exact h.mul_right _
      · exact h.add_one.mul_left _
    obtain ⟨t, ht⟩ := hev
    have hprod : (k + 4 + 1) * (k + 4 + 2) =
        (k + 1) * (k + 2) + 2 * (4 * k + 14) := by ring
    have hE : ((k + 4 + 1) * (k + 4 + 2)) / 2 =
        ((k + 1) * (k + 2)) / 2 + (4 * k + 14) := by omega
    have hpow1 : (-1 : ℝ) ^ ((k + 4) + 1) = (-1 : ℝ) ^ (k + 1) := by
      rw [show (k + 4) + 1 = (k + 1) + 4 by ring, pow_add]
      norm_num
    have hpow2 : (-1 : ℝ) ^ (((k + 4 + 1) * (k + 4 + 2)) / 2) =
        (-1 : ℝ) ^ (((k + 1) * (k + 2)) / 2) := by
      have hevpow : (-1 : ℝ) ^ (4 * k + 14) = 1 := by
        rw [show 4 * k + 14 = 2 * (2 * k + 7) by ring, pow_mul]
        norm_num
      rw [hE, pow_add, hevpow, mul_one]
    unfold A047260.P13311051247611347756.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hpow (k + 4), hpow k]
    push_cast
    rw [hpow1, hpow2]
    ring
  have hmain : ∀ n : ℕ, A047260.P13311051247611347756.a n =
      (A047260.P13222535487743843889.a n : ℝ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · rw [hb0]
        unfold A047260.P13311051247611347756.a
        simp only [SequenceMachineLib.memo_apply]
        norm_num [hpow 0]
      · rw [hb1]
        unfold A047260.P13311051247611347756.a
        simp only [SequenceMachineLib.memo_apply]
        norm_num [hpow 1]
      · rw [hb2]
        unfold A047260.P13311051247611347756.a
        simp only [SequenceMachineLib.memo_apply]
        norm_num [hpow 2]
      · rw [hb3]
        unfold A047260.P13311051247611347756.a
        simp only [SequenceMachineLib.memo_apply]
        norm_num [hpow 3]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
      rw [hform_step k, ih k (by omega), hb_step k]
      simp
  unfold A047260.P13311051247611347756.Spec
  intro n
  have hA : A047260 (n + 1) =
      ((A047260.P13222535487743843889.a n : ℕ) : ℤ) := by
    simp [A047260]
  rw [hA, hmain n]
  simp
