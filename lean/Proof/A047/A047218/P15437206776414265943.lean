import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-n²%5]` -/
theorem A047218.P15437206776414265943.correct : A047218.P15437206776414265943.Spec := by
  have hf : ∀ j : ℕ, P15437206776414265943.f1 j = (j : ℤ) - ((j ^ 2 % 5 : ℕ) : ℤ) := by
    intro j
    simp only [P15437206776414265943.f1, SequenceMachineLib.memo_apply]
  have hsq : ∀ j : ℕ, j ^ 2 % 5 = (j % 5) ^ 2 % 5 := by
    intro j
    rw [pow_two j, Nat.mul_mod, pow_two (j % 5)]
  have hfR0 : ∀ j : ℕ, j % 5 = 0 → P15437206776414265943.f1 j = (j : ℤ) := by
    intro j hj
    have h2 : j ^ 2 % 5 = 0 := by simp [hsq j, hj]
    rw [hf j, h2]
    simp
  have hfR1 : ∀ j : ℕ, j % 5 = 1 → P15437206776414265943.f1 j = (j : ℤ) - 1 := by
    intro j hj
    have h2 : j ^ 2 % 5 = 1 := by simp [hsq j, hj]
    rw [hf j, h2]
    simp
  have hfR2 : ∀ j : ℕ, j % 5 = 2 → P15437206776414265943.f1 j = (j : ℤ) - 4 := by
    intro j hj
    have h2 : j ^ 2 % 5 = 4 := by simp [hsq j, hj]
    rw [hf j, h2]
    norm_num
  have hfR3 : ∀ j : ℕ, j % 5 = 3 → P15437206776414265943.f1 j = (j : ℤ) - 4 := by
    intro j hj
    have h2 : j ^ 2 % 5 = 4 := by simp [hsq j, hj]
    rw [hf j, h2]
    norm_num
  have hfR4 : ∀ j : ℕ, j % 5 = 4 → P15437206776414265943.f1 j = (j : ℤ) - 1 := by
    intro j hj
    have h2 : j ^ 2 % 5 = 1 := by simp [hsq j, hj]
    rw [hf j, h2]
    simp
  have hub : ∀ l : ℕ, P15437206776414265943.f1 l ≤ (l : ℤ) := by
    intro l
    rw [hf l]
    have hz : (0 : ℤ) ≤ ((l ^ 2 % 5 : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
    linarith
  have hP : ∀ j : ℕ, (∀ l < j, P15437206776414265943.f1 l < P15437206776414265943.f1 j) ↔
      (j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4))) := by
    intro j
    constructor
    · intro hrec
      have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
      have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
      rcases hcases with h | h | h | h | h
      · by_cases hj0 : j = 0
        · exact Or.inl hj0
        · exact Or.inr ⟨by omega, Or.inl h⟩
      · exfalso
        have hlt' := hrec (j - 1) (by omega)
        have hm1 : (j - 1) % 5 = 0 := by omega
        rw [hfR0 _ hm1, hfR1 _ h] at hlt'
        have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hcast] at hlt'
        linarith
      · exfalso
        have hlt' := hrec (j - 2) (by omega)
        have hm0 : (j - 2) % 5 = 0 := by omega
        rw [hfR0 _ hm0, hfR2 _ h] at hlt'
        have hcast : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
        rw [hcast] at hlt'
        linarith
      · exfalso
        have hlt' := hrec (j - 3) (by omega)
        have hm0 : (j - 3) % 5 = 0 := by omega
        rw [hfR0 _ hm0, hfR3 _ h] at hlt'
        have hcast : ((j - 3 : ℕ) : ℤ) = (j : ℤ) - 3 := by omega
        rw [hcast] at hlt'
        linarith
      · exact Or.inr ⟨by omega, Or.inr h⟩
    · intro hQ l hl
      rcases hQ with hj0 | ⟨hj4, hmod⟩
      · subst hj0
        exact (Nat.not_lt_zero l hl).elim
      · rcases hmod with hm | hm
        · rw [hfR0 _ hm]
          have hle := hub l
          have hltz : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
          linarith
        · rw [hfR4 _ hm]
          by_cases hl1 : l = j - 1
          · subst hl1
            have hm3 : (j - 1) % 5 = 3 := by omega
            rw [hfR3 _ hm3]
            have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
            rw [hcast]
            linarith
          · have hle := hub l
            have hle2 : (l : ℤ) ≤ (j : ℤ) - 2 := by omega
            linarith
  have hQ4 : ∀ k : ℕ, (5 * k + 4 = 0 ∨ (4 ≤ 5 * k + 4 ∧ ((5 * k + 4) % 5 = 0 ∨ (5 * k + 4) % 5 = 4))) := by
    intro k
    exact Or.inr ⟨by omega, Or.inr (by omega)⟩
  have hQ5 : ∀ k : ℕ, (5 * k + 5 = 0 ∨ (4 ≤ 5 * k + 5 ∧ ((5 * k + 5) % 5 = 0 ∨ (5 * k + 5) % 5 = 4))) := by
    intro k
    exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  have hNQ6 : ∀ k : ℕ, ¬ (5 * k + 6 = 0 ∨ (4 ≤ 5 * k + 6 ∧ ((5 * k + 6) % 5 = 0 ∨ (5 * k + 6) % 5 = 4))) := by
    intro k h
    rcases h with h | h
    · omega
    · rcases h.2 with h2 | h2 <;> omega
  have hNQ7 : ∀ k : ℕ, ¬ (5 * k + 7 = 0 ∨ (4 ≤ 5 * k + 7 ∧ ((5 * k + 7) % 5 = 0 ∨ (5 * k + 7) % 5 = 4))) := by
    intro k h
    rcases h with h | h
    · omega
    · rcases h.2 with h2 | h2 <;> omega
  have hNQ8 : ∀ k : ℕ, ¬ (5 * k + 8 = 0 ∨ (4 ≤ 5 * k + 8 ∧ ((5 * k + 8) % 5 = 0 ∨ (5 * k + 8) % 5 = 4))) := by
    intro k h
    rcases h with h | h
    · omega
    · rcases h.2 with h2 | h2 <;> omega
  have hcount4 : ∀ k : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4))) (5 * k + 4) = 2 * k + 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 5 * (k + 1) + 4 = (5 * k + 8) + 1 by ring, Nat.count_succ, if_neg (hNQ8 k),
        show 5 * k + 8 = (5 * k + 7) + 1 by ring, Nat.count_succ, if_neg (hNQ7 k),
        show 5 * k + 7 = (5 * k + 6) + 1 by ring, Nat.count_succ, if_neg (hNQ6 k),
        show 5 * k + 6 = (5 * k + 5) + 1 by ring, Nat.count_succ, if_pos (hQ5 k),
        show 5 * k + 5 = (5 * k + 4) + 1 by ring, Nat.count_succ, if_pos (hQ4 k), ih]
      omega
  have hcount5 : ∀ k : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4))) (5 * k + 5) = 2 * k + 2 := by
    intro k
    rw [show 5 * k + 5 = (5 * k + 4) + 1 by ring, Nat.count_succ, if_pos (hQ4 k), hcount4 k]
  have hnth_zero : Nat.nth (fun j : ℕ => ∀ l < j, P15437206776414265943.f1 l < P15437206776414265943.f1 j) 0 = 0 := by
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4)))
        (Nat.count (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4))) 0) = 0 :=
      Nat.nth_count (Or.inl rfl)
    simp only [hP]
    simpa using h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P15437206776414265943.f1 l < P15437206776414265943.f1 j) (2 * k + 1) = 5 * k + 4 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4)))
        (Nat.count (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4))) (5 * k + 4)) = 5 * k + 4 :=
      Nat.nth_count (hQ4 k)
    rw [hcount4 k] at h
    simp only [hP]
    exact h
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P15437206776414265943.f1 l < P15437206776414265943.f1 j) (2 * k + 2) = 5 * k + 5 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4)))
        (Nat.count (fun j : ℕ => j = 0 ∨ (4 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 4))) (5 * k + 5)) = 5 * k + 5 :=
      Nat.nth_count (hQ5 k)
    rw [hcount5 k] at h
    simp only [hP]
    exact h
  have hval0 : P15437206776414265943.f1 0 = 0 := by
    rw [hfR0 0 (by norm_num)]
    simp
  have hval4 : ∀ k : ℕ, P15437206776414265943.f1 (5 * k + 4) = 5 * (k : ℤ) + 3 := by
    intro k
    rw [hfR4 _ (by omega)]
    push_cast
    ring
  have hval5 : ∀ k : ℕ, P15437206776414265943.f1 (5 * k + 5) = 5 * (k : ℤ) + 5 := by
    intro k
    rw [hfR0 _ (by omega)]
    push_cast
    ring
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    simp only [P15437206776414265943.a, SequenceMachineLib.memo_apply, A047218,
      A047218.P12362791311827323868.a, Nat.add_sub_cancel]
    rw [SequenceMachineLib.nth_eq, hnth_zero, hval0]
    norm_num
  · have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hpar | hpar
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
      subst hk
      simp only [P15437206776414265943.a, SequenceMachineLib.memo_apply, A047218,
        A047218.P12362791311827323868.a, Nat.add_sub_cancel]
      rw [SequenceMachineLib.nth_eq, hnth_even k, hval5 k, eq_sub_iff_add_eq]
      symm
      rw [Int.floor_eq_iff]
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      constructor <;> push_cast <;> linarith
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      subst hk
      simp only [P15437206776414265943.a, SequenceMachineLib.memo_apply, A047218,
        A047218.P12362791311827323868.a, Nat.add_sub_cancel]
      rw [SequenceMachineLib.nth_eq, hnth_odd k, hval4 k, eq_sub_iff_add_eq]
      symm
      rw [Int.floor_eq_iff]
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      constructor <;> push_cast <;> linarith
