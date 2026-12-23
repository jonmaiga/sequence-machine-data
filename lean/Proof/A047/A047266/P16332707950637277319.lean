import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/(5-a(n-3))]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1` -/
theorem A047266.P16332707950637277319.correct : A047266.P16332707950637277319.Spec := by
  have hf0 : P16332707950637277319.f1 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 4, 1] : List ℚ) (fun n f1 => 4 / (5 - f1 (n - 3))) (show 0 < ([0, 1, 4, 1] : List ℚ).length by decide)
  have hf1v : P16332707950637277319.f1 1 = 1 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 4, 1] : List ℚ) (fun n f1 => 4 / (5 - f1 (n - 3))) (show 1 < ([0, 1, 4, 1] : List ℚ).length by decide)
  have hf2 : P16332707950637277319.f1 2 = 4 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 4, 1] : List ℚ) (fun n f1 => 4 / (5 - f1 (n - 3))) (show 2 < ([0, 1, 4, 1] : List ℚ).length by decide)
  have hf3 : P16332707950637277319.f1 3 = 1 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 4, 1] : List ℚ) (fun n f1 => 4 / (5 - f1 (n - 3))) (show 3 < ([0, 1, 4, 1] : List ℚ).length by decide)
  have hb0Z : A047266.P2940400626504877787.a 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 0 < ([0, 1, 5, 6] : List ℤ).length by decide)
  have hb1Z : A047266.P2940400626504877787.a 1 = 1 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 1 < ([0, 1, 5, 6] : List ℤ).length by decide)
  have hb2Z : A047266.P2940400626504877787.a 2 = 5 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 2 < ([0, 1, 5, 6] : List ℤ).length by decide)
  have hb3Z : A047266.P2940400626504877787.a 3 = 6 := by
    exact SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 3 < ([0, 1, 5, 6] : List ℤ).length by decide)
  have hf_step : ∀ k : ℕ, 4 ≤ k → P16332707950637277319.f1 k = 4 / (5 - P16332707950637277319.f1 (k - 3)) := by
    intro k hk
    have hlen : ([0, 1, 4, 1] : List ℚ).length ≤ k := by
      show 4 ≤ k
      exact hk
    have hlt : k - 3 < k := by omega
    unfold P16332707950637277319.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hb_step : ∀ k : ℕ, 4 ≤ k → A047266.P2940400626504877787.a k = A047266.P2940400626504877787.a (k - 1) + A047266.P2940400626504877787.a (k - 3) - A047266.P2940400626504877787.a (k - 4) := by
    intro k hk
    have hlen : ([0, 1, 5, 6] : List ℤ).length ≤ k := by
      show 4 ≤ k
      exact hk
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    unfold A047266.P2940400626504877787.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h3, h4]
  have ha_eq : ∀ m : ℕ, P16332707950637277319.a m = ∑ j ∈ Finset.range (m + 1), P16332707950637277319.f1 j := fun m => rfl
  have ha_succ : ∀ m : ℕ, P16332707950637277319.a (m + 1) = P16332707950637277319.a m + P16332707950637277319.f1 (m + 1) := by
    intro m
    rw [ha_eq (m + 1), ha_eq m, Finset.sum_range_succ]
  have key : ∀ n : ℕ, P16332707950637277319.a n = (A047266.P2940400626504877787.a n : ℚ) ∧ (n = 0 ∨ P16332707950637277319.f1 n = 1 ∨ P16332707950637277319.f1 n = 4) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [ha_eq, Finset.sum_range_succ, hf0, hf1v, hf2, hf3, hb0Z, hb1Z, hb2Z, hb3Z] <;> norm_num [hf0, hf1v, hf2, hf3]
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have hf3cases : P16332707950637277319.f1 (n - 3) = 1 ∨ P16332707950637277319.f1 (n - 3) = 4 := by
        rcases ih3.2 with h | h | h
        · exfalso
          omega
        · exact Or.inl h
        · exact Or.inr h
      have hfn : P16332707950637277319.f1 n = P16332707950637277319.f1 (n - 3) := by
        rw [hf_step n hn4]
        rcases hf3cases with h | h <;> rw [h] <;> norm_num
      have han : P16332707950637277319.a n = P16332707950637277319.a (n - 1) + P16332707950637277319.f1 n := by
        have h := ha_succ (n - 1)
        have e : n - 1 + 1 = n := by omega
        rw [e] at h
        exact h
      have ha3 : P16332707950637277319.a (n - 3) = P16332707950637277319.a (n - 4) + P16332707950637277319.f1 (n - 3) := by
        have h := ha_succ (n - 4)
        have e : n - 4 + 1 = n - 3 := by omega
        rw [e] at h
        exact h
      rw [ih3.1, ih4.1] at ha3
      have hfdiff : P16332707950637277319.f1 (n - 3) = (A047266.P2940400626504877787.a (n - 3) : ℚ) - (A047266.P2940400626504877787.a (n - 4) : ℚ) := by
        linarith
      have hb_n : (A047266.P2940400626504877787.a n : ℚ) = (A047266.P2940400626504877787.a (n - 1) : ℚ) + (A047266.P2940400626504877787.a (n - 3) : ℚ) - (A047266.P2940400626504877787.a (n - 4) : ℚ) := by
        exact_mod_cast hb_step n hn4
      have han_eq : P16332707950637277319.a n = (A047266.P2940400626504877787.a n : ℚ) := by
        rw [han, ih1.1, hfn, hfdiff, hb_n]
        ring
      refine ⟨han_eq, ?_⟩
      rcases hf3cases with h | h
      · right
        left
        rw [hfn, h]
      · right
        right
        rw [hfn, h]
  intro n
  have h := (key n).1
  have e : A047266 (n + 1) = A047266.P2940400626504877787.a n := by simp [A047266]
  rw [e]
  exact h
