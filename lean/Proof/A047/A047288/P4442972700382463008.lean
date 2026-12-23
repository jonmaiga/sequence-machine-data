import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)²]+n` -/
theorem A047288.P4442972700382463008.correct : A047288.P4442972700382463008.Spec := by
  have hgcd_even : ∀ k : ℕ, Nat.gcd 2 (2 * k) = 2 := by
    intro k
    have hmod : (2 * k) % 2 = 0 := by omega
    calc Nat.gcd 2 (2 * k) = Nat.gcd ((2 * k) % 2) 2 := by rw [Nat.gcd_rec]
      _ = 2 := by rw [hmod]; simp
  have hgcd_odd : ∀ k : ℕ, Nat.gcd 2 (2 * k + 1) = 1 := by
    intro k
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    calc Nat.gcd 2 (2 * k + 1) = Nat.gcd ((2 * k + 1) % 2) 2 := by rw [Nat.gcd_rec]
      _ = 1 := by rw [hmod]; simp
  have hf_even : ∀ k : ℕ, P4442972700382463008.f1 (2 * k) = 4 := by
    intro k
    simp [P4442972700382463008.f1, hgcd_even k]
  have hf_odd : ∀ k : ℕ, P4442972700382463008.f1 (2 * k + 1) = 1 := by
    intro k
    simp [P4442972700382463008.f1, hgcd_odd k]
  have hf_even_next : ∀ k : ℕ, P4442972700382463008.f1 (2 * k + 2) = 4 := by
    intro k
    have hindex : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [hindex]
    exact hf_even (k + 1)
  have hsum_even : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), P4442972700382463008.f1 j) = 5 * k + 4 := by
    intro k
    induction k with
    | zero => simp [hf_even 0]
    | succ k ih =>
      show (∑ j ∈ Finset.range (2 * (k + 1) + 1), P4442972700382463008.f1 j) = 5 * (k + 1) + 4
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih, hf_odd k, hf_even_next k]
      ring
  have hsum_odd : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1 + 1), P4442972700382463008.f1 j) = 5 * k + 5 := by
    intro k
    rw [Finset.sum_range_succ, hsum_even k, hf_odd k]
  have hB0 : A047288.P5430313875407042524.a 0 = 4 := by
    have hlt0 : (0 : ℕ) < [4].length := by decide
    have h := SequenceMachineLib.rec_of_lt [4] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) hlt0
    simpa [A047288.P5430313875407042524.a] using h
  have hBrec : ∀ n : ℕ, 1 ≤ n → A047288.P5430313875407042524.a n = (7 * (n + 1) : ℤ) - A047288.P5430313875407042524.a (n - 1) - 4 := by
    intro n hn
    have hlen : [4].length ≤ n := by simpa using hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([4] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) hlen
    simp [hlt] at h
    simpa [A047288.P5430313875407042524.a] using h
  have hBpair : ∀ k : ℕ, A047288.P5430313875407042524.a (2 * k) = ((7 * k + 4 : ℕ) : ℤ) ∧ A047288.P5430313875407042524.a (2 * k + 1) = ((7 * k + 6 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hB0
      · have h1 := hBrec 1 (by omega)
        rw [show (1 - 1 : ℕ) = 0 by omega, hB0] at h1
        have hB1 : A047288.P5430313875407042524.a 1 = 6 := by
          rw [h1]
          norm_num
        simpa using hB1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have he : A047288.P5430313875407042524.a (2 * (k + 1)) = ((7 * (k + 1) + 4 : ℕ) : ℤ) := by
        have h := hBrec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih1] at h
        rw [h]
        push_cast
        ring
      have ho : A047288.P5430313875407042524.a (2 * (k + 1) + 1) = ((7 * (k + 1) + 6 : ℕ) : ℤ) := by
        have h := hBrec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, he] at h
        rw [h]
        push_cast
        ring
      show A047288.P5430313875407042524.a (2 * (k + 1)) = ((7 * (k + 1) + 4 : ℕ) : ℤ) ∧ A047288.P5430313875407042524.a (2 * (k + 1) + 1) = ((7 * (k + 1) + 6 : ℕ) : ℤ)
      exact ⟨he, ho⟩
  intro n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    simp only [A047288, P4442972700382463008.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hsum_even k, (hBpair k).1]
    push_cast
    ring
  · subst hk
    simp only [A047288, P4442972700382463008.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hsum_odd k, (hBpair k).2]
    push_cast
    ring
