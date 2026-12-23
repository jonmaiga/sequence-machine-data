import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n^3)]+n` -/
theorem A047288.P12682705480378535899.correct : A047288.P12682705480378535899.Spec := by
  have hf : ∀ j : ℕ, P12682705480378535899.f1 j = if j % 2 = 0 then 4 else 1 := by
    intro j
    have h4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
      have hlt := Nat.mod_lt j (show 0 < 4 by norm_num)
      omega
    have hcube : (j ^ 3) % 4 = ((j % 4) ^ 3) % 4 := Nat.pow_mod j 3 4
    simp only [P12682705480378535899.f1, SequenceMachineLib.memo_apply]
    rcases h4 with h | h | h | h
    · have hc : (j ^ 3) % 4 = 0 := by simp [hcube, h]
      rw [if_pos (by omega), Nat.gcd_rec, hc]
      simp
    · have hc : (j ^ 3) % 4 = 1 := by simp [hcube, h]
      rw [if_neg (by omega), Nat.gcd_rec, hc]
      simp
    · have hc : (j ^ 3) % 4 = 0 := by simp [hcube, h]
      rw [if_pos (by omega), Nat.gcd_rec, hc]
      simp
    · have hc : (j ^ 3) % 4 = 3 := by simp [hcube, h]
      rw [if_neg (by omega), Nat.gcd_rec, hc]
      decide
  have hpair : ∀ m : ℕ, P12682705480378535899.f1 (m + 1) + P12682705480378535899.f1 m = 5 := by
    intro m
    rw [hf (m + 1), hf m]
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by
      have hlt := Nat.mod_lt m (show 0 < 2 by norm_num)
      omega
    rcases hm with h | h
    · have h1 : (m + 1) % 2 = 1 := by omega
      rw [if_neg (by omega), if_pos h]
    · have h1 : (m + 1) % 2 = 0 := by omega
      rw [if_pos h1, if_neg (by omega)]
  have hAeq : ∀ n : ℕ, P12682705480378535899.a n = (∑ j ∈ Finset.range (n + 1), P12682705480378535899.f1 j) + n := by
    intro n
    simp only [P12682705480378535899.a, SequenceMachineLib.memo_apply]
  have hf0 : P12682705480378535899.f1 0 = 4 := by simp [hf]
  have hf1 : P12682705480378535899.f1 1 = 1 := by simp [hf]
  have hA0 : P12682705480378535899.a 0 = 4 := by simp [hAeq, hf0]
  have hA1 : P12682705480378535899.a 1 = 6 := by simp [hAeq, Finset.sum_range_succ, hf0, hf1]
  have hB0 : P5430313875407042524.a 0 = 4 := by
    have hlt : 0 < ([4] : List ℤ).length := by simp
    simp only [P5430313875407042524.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hBstep : ∀ n : ℕ, P5430313875407042524.a (n + 1) = 7 * ((n : ℤ) + 2) - P5430313875407042524.a n - 4 := by
    intro n
    have hle : ([4] : List ℤ).length ≤ n + 1 := by simp <;> omega
    simp only [P5430313875407042524.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hB1 : P5430313875407042524.a 1 = 6 := by simpa [hB0] using hBstep 0
  have hB2 : ∀ m : ℕ, P5430313875407042524.a ((m + 1) + 1) = P5430313875407042524.a m + 7 := by
    intro m
    have h1 := hBstep (m + 1)
    have h2 := hBstep m
    push_cast at h1 h2
    linarith
  have hA2 : ∀ m : ℕ, P12682705480378535899.a ((m + 1) + 1) = P12682705480378535899.a m + 7 := by
    intro m
    rw [hAeq ((m + 1) + 1), hAeq m]
    have hs1 := Finset.sum_range_succ (fun j => P12682705480378535899.f1 j) ((m + 1) + 1)
    have hs2 := Finset.sum_range_succ (fun j => P12682705480378535899.f1 j) (m + 1)
    rw [hs1, hs2]
    have hp := hpair (m + 1)
    omega
  have keypair : ∀ n : ℕ, ((P12682705480378535899.a n : ℤ) = P5430313875407042524.a n) ∧ ((P12682705480378535899.a (n + 1) : ℤ) = P5430313875407042524.a (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hA0, hB0]
      · simp [hA1, hB1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hA2 k, hB2 k]
      push_cast
      linarith [ih.1]
  have key : ∀ n : ℕ, (P12682705480378535899.a n : ℤ) = P5430313875407042524.a n := fun n => (keypair n).1
  intro n
  simp only [A047288, Nat.add_sub_cancel]
  exact key n
