import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n²%6+n]` -/
theorem A047238.P12687854041625294554.correct : A047238.P12687854041625294554.Spec := by
  intro n
  have hf_eq : ∀ j : ℕ, P12687854041625294554.f1 j = j + (j % 6) ^ 2 % 6 := by
    intro j
    have hmod : j ^ 2 % 6 = (j % 6) ^ 2 % 6 := by
      rw [pow_two, pow_two, Nat.mul_mod]
    simp only [P12687854041625294554.f1, SequenceMachineLib.memo_apply]
    rw [hmod]
    omega
  have hf_mod0 : ∀ j : ℕ, j % 6 = 0 → P12687854041625294554.f1 j = j := by
    intro j hj
    rw [hf_eq j, hj] <;> norm_num
  have hf_mod1 : ∀ j : ℕ, j % 6 = 1 → P12687854041625294554.f1 j = j + 1 := by
    intro j hj
    rw [hf_eq j, hj] <;> norm_num
  have hf_mod2 : ∀ j : ℕ, j % 6 = 2 → P12687854041625294554.f1 j = j + 4 := by
    intro j hj
    rw [hf_eq j, hj] <;> norm_num
  have hf_mod3 : ∀ j : ℕ, j % 6 = 3 → P12687854041625294554.f1 j = j + 3 := by
    intro j hj
    rw [hf_eq j, hj] <;> norm_num
  have hf_mod4 : ∀ j : ℕ, j % 6 = 4 → P12687854041625294554.f1 j = j + 4 := by
    intro j hj
    rw [hf_eq j, hj] <;> norm_num
  have hf_mod5 : ∀ j : ℕ, j % 6 = 5 → P12687854041625294554.f1 j = j + 1 := by
    intro j hj
    rw [hf_eq j, hj] <;> norm_num
  have hf0 : P12687854041625294554.f1 0 = 0 := hf_mod0 0 rfl
  have hf1 : P12687854041625294554.f1 1 = 2 := hf_mod1 1 rfl
  have hf_even : ∀ m : ℕ, P12687854041625294554.f1 (6 * m + 2) = 6 * m + 6 := by
    intro m
    have h := hf_mod2 (6 * m + 2) (by omega)
    rw [h] <;> ring
  have hf_odd : ∀ m : ℕ, P12687854041625294554.f1 (6 * m + 4) = 6 * m + 8 := by
    intro m
    have h := hf_mod4 (6 * m + 4) (by omega)
    rw [h] <;> ring
  have hbound : ∀ l : ℕ, P12687854041625294554.f1 l ≤ l + 4 := by
    intro l
    have hr : l % 6 = 0 ∨ l % 6 = 1 ∨ l % 6 = 2 ∨ l % 6 = 3 ∨ l % 6 = 4 ∨ l % 6 = 5 := by omega
    rcases hr with h | h | h | h | h | h
    · rw [hf_mod0 l h] <;> omega
    · rw [hf_mod1 l h] <;> omega
    · rw [hf_mod2 l h] <;> omega
    · rw [hf_mod3 l h] <;> omega
    · rw [hf_mod4 l h] <;> omega
    · rw [hf_mod5 l h] <;> omega
  have hP_iff : ∀ j : ℕ, (∀ l < j, P12687854041625294554.f1 l < P12687854041625294554.f1 j) ↔ (j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) := by
    intro j
    constructor
    · intro hlt
      have hr : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · by_cases hj0 : j = 0
        · exact Or.inl hj0
        · exfalso
          have hcontra := hlt (j - 2) (by omega)
          rw [hf_mod4 (j - 2) (by omega), hf_mod0 j h] at hcontra
          omega
      · by_cases hj1 : j = 1
        · exact Or.inr (Or.inl hj1)
        · exfalso
          have hcontra := hlt (j - 3) (by omega)
          rw [hf_mod4 (j - 3) (by omega), hf_mod1 j h] at hcontra
          omega
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso
        have hcontra := hlt (j - 1) (by omega)
        rw [hf_mod2 (j - 1) (by omega), hf_mod3 j h] at hcontra
        omega
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso
        have hcontra := hlt (j - 1) (by omega)
        rw [hf_mod4 (j - 1) (by omega), hf_mod5 j h] at hcontra
        omega
    · intro hQ l hl
      rcases hQ with rfl | rfl | h | h
      · omega
      · have hl0 : l = 0 := by omega
        subst hl0
        rw [hf0, hf1] <;> norm_num
      · rw [hf_mod2 j h]
        have hb := hbound l
        omega
      · rw [hf_mod4 j h]
        have hb := hbound l
        omega
  have hc_pos : ∀ n : ℕ, (n = 0 ∨ n = 1 ∨ n % 6 = 2 ∨ n % 6 = 4) → Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (n + 1) = Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) n + 1 := by
    intro n hn
    rw [Nat.count_succ, if_pos hn]
  have hc_neg : ∀ n : ℕ, ¬(n = 0 ∨ n = 1 ∨ n % 6 = 2 ∨ n % 6 = 4) → Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (n + 1) = Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) n := by
    intro n hn
    rw [Nat.count_succ, if_neg hn] <;> omega
  have hcount2 : ∀ m : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * m + 2) = 2 * m + 2 := by
    intro m
    induction m with
    | zero =>
      rw [show 6 * 0 + 2 = 1 + 1 from rfl, hc_pos 1 (by omega), hc_pos 0 (by omega)] <;> simp
    | succ m ih =>
      rw [show 6 * (m + 1) + 2 = (6 * m + 7) + 1 by ring, hc_neg (6 * m + 7) (by omega), show 6 * m + 7 = (6 * m + 6) + 1 by ring, hc_neg (6 * m + 6) (by omega), show 6 * m + 6 = (6 * m + 5) + 1 by ring, hc_neg (6 * m + 5) (by omega), show 6 * m + 5 = (6 * m + 4) + 1 by ring, hc_pos (6 * m + 4) (by omega), show 6 * m + 4 = (6 * m + 3) + 1 by ring, hc_neg (6 * m + 3) (by omega), show 6 * m + 3 = (6 * m + 2) + 1 by ring, hc_pos (6 * m + 2) (by omega), ih] <;> ring
  have hcount4 : ∀ m : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * m + 4) = 2 * m + 3 := by
    intro m
    rw [show 6 * m + 4 = (6 * m + 3) + 1 by ring, hc_neg (6 * m + 3) (by omega), show 6 * m + 3 = (6 * m + 2) + 1 by ring, hc_pos (6 * m + 2) (by omega), hcount2 m] <;> ring
  have hnth0 : Nat.nth (fun j : ℕ => ∀ l < j, P12687854041625294554.f1 l < P12687854041625294554.f1 j) 0 = 0 := by
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 0) = 0 := Nat.nth_count (Or.inl rfl)
    simp only [hP_iff]
    simpa using h
  have hcount1 : Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hc_pos 0 (by omega)] <;> simp
  have hnth1 : Nat.nth (fun j : ℕ => ∀ l < j, P12687854041625294554.f1 l < P12687854041625294554.f1 j) 1 = 1 := by
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 1) = 1 := Nat.nth_count (Or.inr (Or.inl rfl))
    rw [hcount1] at h
    simp only [hP_iff]
    exact h
  have hnth_even : ∀ m : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P12687854041625294554.f1 l < P12687854041625294554.f1 j) (2 * m + 2) = 6 * m + 2 := by
    intro m
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * m + 2)) = 6 * m + 2 := Nat.nth_count (Or.inr (Or.inr (Or.inl (by omega))))
    rw [hcount2 m] at h
    simp only [hP_iff]
    exact h
  have hnth_odd : ∀ m : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P12687854041625294554.f1 l < P12687854041625294554.f1 j) (2 * m + 3) = 6 * m + 4 := by
    intro m
    have h : Nat.nth (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (Nat.count (fun j : ℕ => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * m + 4)) = 6 * m + 4 := Nat.nth_count (Or.inr (Or.inr (Or.inr (by omega))))
    rw [hcount4 m] at h
    simp only [hP_iff]
    exact h
  have hLHS : ∀ n : ℕ, P12687854041625294554.a n = P12687854041625294554.f1 (Nat.nth (fun j : ℕ => ∀ l < j, P12687854041625294554.f1 l < P12687854041625294554.f1 j) n) := by
    intro n
    simp only [P12687854041625294554.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hRHS : ∀ n : ℕ, A047238 (n + 1) = 2 * ⌊(3 * (n : ℚ)) / 2⌋ := by
    intro n
    simp only [A047238, A047238.P14260397073045125418.a, SequenceMachineLib.memo_apply]
    rw [show n + 1 - 1 = n by omega]
  by_cases hn0 : n = 0
  · subst hn0
    rw [hLHS 0, hRHS 0, hnth0, hf0]
    norm_num
  by_cases hn1 : n = 1
  · subst hn1
    rw [hLHS 1, hRHS 1, hnth1, hf1]
    norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m + 2 ∨ n = 2 * m + 3 := ⟨n / 2 - 1, by omega⟩
  rcases hm with rfl | rfl
  · rw [hLHS _, hRHS _, hnth_even m, hf_even m]
    have hfloor : ⌊(3 * ((2 * m + 2 : ℕ) : ℚ)) / 2⌋ = 3 * (m : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfloor]
    push_cast
    ring
  · rw [hLHS _, hRHS _, hnth_odd m, hf_odd m]
    have hfloor : ⌊(3 * ((2 * m + 3 : ℕ) : ℚ)) / 2⌋ = 3 * (m : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfloor]
    push_cast
    ring
