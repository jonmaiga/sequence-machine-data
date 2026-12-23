import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n/(n%7)!]` -/
theorem A047274.P10886486535733290430.correct : A047274.P10886486535733290430.Spec := by
  intro n
  have hf_eq : ∀ j : ℕ, P10886486535733290430.f1 j = (j : ℚ) / (Nat.factorial (j % 7) : ℚ) := by
    intro j
    simp only [P10886486535733290430.f1, SequenceMachineLib.memo_apply]
  have hf_of01 : ∀ j : ℕ, j % 7 = 0 ∨ j % 7 = 1 → P10886486535733290430.f1 j = (j : ℚ) := by
    intro j hj
    rw [hf_eq]
    rcases hj with h | h <;> rw [h] <;> norm_num
  have hf_le : ∀ j : ℕ, P10886486535733290430.f1 j ≤ (j : ℚ) := by
    intro j
    rw [hf_eq j]
    have hdpos : (0 : ℚ) < (Nat.factorial (j % 7) : ℚ) := by
      exact_mod_cast Nat.factorial_pos _
    have hd1 : (1 : ℚ) ≤ (Nat.factorial (j % 7) : ℚ) := by
      exact_mod_cast Nat.factorial_pos _
    have hj : (0 : ℚ) ≤ (j : ℚ) := by positivity
    rw [div_le_iff₀ hdpos]
    calc
      (j : ℚ) = (j : ℚ) * 1 := by ring
      _ ≤ (j : ℚ) * (Nat.factorial (j % 7) : ℚ) := mul_le_mul_of_nonneg_left hd1 hj
  have hnon : ∀ j : ℕ, j % 7 ≠ 0 → j % 7 ≠ 1 → ∃ l : ℕ, l < j ∧ P10886486535733290430.f1 j ≤ P10886486535733290430.f1 l := by
    intro j hj0 hj1
    set k := j / 7 with hk
    refine ⟨7 * k + 1, by omega, ?_⟩
    have hlmod : (7 * k + 1) % 7 = 1 := by omega
    have hfl : P10886486535733290430.f1 (7 * k + 1) = ((7 * k + 1 : ℕ) : ℚ) :=
      hf_of01 _ (Or.inr hlmod)
    rw [hf_eq j, hfl]
    have hdecomp : j = 7 * k + j % 7 := by omega
    have hjc : (j : ℚ) = 7 * (k : ℚ) + ((j % 7 : ℕ) : ℚ) := by exact_mod_cast hdecomp
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hcases : j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
      have hlt : j % 7 < 7 := Nat.mod_lt j (show 0 < 7 by norm_num)
      omega
    rcases hcases with h | h | h | h | h
    · rw [h] at hjc
      rw [h]
      have hfact : (Nat.factorial 2 : ℚ) = 2 := by
        have hf2 : Nat.factorial 2 = 2 := by rfl
        rw [hf2]
        norm_num
      rw [hfact, hjc, div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
      push_cast
      linarith
    · rw [h] at hjc
      rw [h]
      have hfact : (Nat.factorial 3 : ℚ) = 6 := by
        have hf3 : Nat.factorial 3 = 6 := by rfl
        rw [hf3]
        norm_num
      rw [hfact, hjc, div_le_iff₀ (by norm_num : (0 : ℚ) < 6)]
      push_cast
      linarith
    · rw [h] at hjc
      rw [h]
      have hfact : (Nat.factorial 4 : ℚ) = 24 := by
        have hf4 : Nat.factorial 4 = 24 := by rfl
        rw [hf4]
        norm_num
      rw [hfact, hjc, div_le_iff₀ (by norm_num : (0 : ℚ) < 24)]
      push_cast
      linarith
    · rw [h] at hjc
      rw [h]
      have hfact : (Nat.factorial 5 : ℚ) = 120 := by
        have hf5 : Nat.factorial 5 = 120 := by rfl
        rw [hf5]
        norm_num
      rw [hfact, hjc, div_le_iff₀ (by norm_num : (0 : ℚ) < 120)]
      push_cast
      linarith
    · rw [h] at hjc
      rw [h]
      have hfact : (Nat.factorial 6 : ℚ) = 720 := by
        have hf6 : Nat.factorial 6 = 720 := by rfl
        rw [hf6]
        norm_num
      rw [hfact, hjc, div_le_iff₀ (by norm_num : (0 : ℚ) < 720)]
      push_cast
      linarith
  have hP : ∀ j : ℕ, (∀ l < j, P10886486535733290430.f1 l < P10886486535733290430.f1 j) ↔ j % 7 = 0 ∨ j % 7 = 1 := by
    intro j
    constructor
    · intro hj
      by_contra hcon
      have hj0 : j % 7 ≠ 0 := fun h => hcon (Or.inl h)
      have hj1 : j % 7 ≠ 1 := fun h => hcon (Or.inr h)
      obtain ⟨l, hl, hle⟩ := hnon j hj0 hj1
      exact absurd (hj l hl) (not_lt.mpr hle)
    · intro hj l hl
      rw [hf_of01 j hj]
      have hle := hf_le l
      have hlj : (l : ℚ) < (j : ℚ) := by exact_mod_cast hl
      exact lt_of_le_of_lt hle hlj
  have hb_rec : ∀ m : ℕ, 1 ≤ m → P7752692210425031981.a m = 7 * ((m : ℤ) + 1) - P7752692210425031981.a (m - 1) - 13 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := m) (by simpa using hm)
    have hlt : m - 1 < m := by omega
    simpa [P7752692210425031981.a, hlt] using h
  have hb0 : P7752692210425031981.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := 0) (by simp)
    simpa [P7752692210425031981.a] using h
  have hb1 : P7752692210425031981.a 1 = 1 := by
    simpa [hb0] using hb_rec 1 (by norm_num)
  have hb_pair : ∀ k : ℕ, P7752692210425031981.a (2 * k) = 7 * (k : ℤ) ∧
      P7752692210425031981.a (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero => simp [hb0, hb1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P7752692210425031981.a (2 * (k + 1)) = 7 * ((k : ℤ) + 1) := by
        have h := hb_rec (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ih1] at h
        rw [h]
        push_cast
        ring
      have hodd : P7752692210425031981.a (2 * (k + 1) + 1) = 7 * ((k : ℤ) + 1) + 1 := by
        have h := hb_rec (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, heven] at h
        rw [h]
        push_cast
        ring
      constructor
      · simpa using heven
      · simpa using hodd
  have hcount7 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1) (7 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : (7 * k) % 7 = 0 ∨ (7 * k) % 7 = 1 := Or.inl (by omega)
      have h1 : (7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 1 := Or.inr (by omega)
      have h2 : ¬ ((7 * k + 2) % 7 = 0 ∨ (7 * k + 2) % 7 = 1) := by omega
      have h3 : ¬ ((7 * k + 3) % 7 = 0 ∨ (7 * k + 3) % 7 = 1) := by omega
      have h4 : ¬ ((7 * k + 4) % 7 = 0 ∨ (7 * k + 4) % 7 = 1) := by omega
      have h5 : ¬ ((7 * k + 5) % 7 = 0 ∨ (7 * k + 5) % 7 = 1) := by omega
      have h6 : ¬ ((7 * k + 6) % 7 = 0 ∨ (7 * k + 6) % 7 = 1) := by omega
      have heq : 7 * (k + 1) = 7 * k + 6 + 1 := by ring
      rw [heq]
      simp [Nat.count_succ, ih, h0, h1, h2, h3, h4, h5, h6] <;> omega
  have hcount7_succ : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1) (7 * k + 1) = 2 * k + 1 := by
    intro k
    have hpoint : (7 * k) % 7 = 0 ∨ (7 * k) % 7 = 1 := Or.inl (by omega)
    simp [Nat.count_succ, hcount7 k, hpoint]
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1) (2 * k) = 7 * k := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1) (7 * k)) = 7 * k :=
      Nat.nth_count (show (7 * k) % 7 = 0 ∨ (7 * k) % 7 = 1 from Or.inl (by omega))
    rw [hcount7 k] at h
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1) (2 * k + 1) = 7 * k + 1 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 1) (7 * k + 1)) = 7 * k + 1 :=
      Nat.nth_count (show (7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 1 from Or.inr (by omega))
    rw [hcount7_succ k] at h
    exact h
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · have hfval : P10886486535733290430.f1 (7 * k) = ((7 * k : ℕ) : ℚ) :=
      hf_of01 _ (Or.inl (by omega))
    simp only [P10886486535733290430.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    simp only [hP]
    rw [hnth_even k, hfval]
    simp only [A047274]
    have e : 2 * k + 1 - 1 = 2 * k := by omega
    rw [e, (hb_pair k).1]
    push_cast <;> ring
  · have hfval : P10886486535733290430.f1 (7 * k + 1) = ((7 * k + 1 : ℕ) : ℚ) :=
      hf_of01 _ (Or.inr (by omega))
    simp only [P10886486535733290430.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    simp only [hP]
    rw [hnth_odd k, hfval]
    simp only [A047274]
    have e : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    rw [e, (hb_pair k).2]
    push_cast <;> ring
