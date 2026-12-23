import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+2-(2*n)%7]` -/
theorem A047385.P13768633281369087541.correct : A047385.P13768633281369087541.Spec := by
  intro n
  have hf_eq : ∀ n c : ℕ, (2 * n) % 7 = c → P13768633281369087541.f1 n = (n : ℤ) + 2 - (c : ℤ) := by
    intro n c hc
    simp only [P13768633281369087541.f1, SequenceMachineLib.memo_apply, hc]
  have hf_le : ∀ n : ℕ, P13768633281369087541.f1 n ≤ (n : ℤ) + 2 := by
    intro n
    simp only [P13768633281369087541.f1, SequenceMachineLib.memo_apply]
    have hnn : (0 : ℤ) ≤ (((2 * n) % 7 : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  have hP : ∀ j : ℕ, (∀ l < j, P13768633281369087541.f1 l < P13768633281369087541.f1 j) ↔ (j % 7 = 0 ∨ j % 7 = 4) := by
    intro j
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 7 ∧ j = 7 * k + r := by
      refine ⟨j / 7, j % 7, Nat.mod_lt _ (by norm_num), ?_⟩
      have h := Nat.mod_add_div j 7
      omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · intro _
        left
        omega
      · intro _ l hl
        have hjv := hf_eq (7 * k + 0) 0 (by omega)
        have hlb := hf_le l
        have hlZ : (l : ℤ) < ((7 * k + 0 : ℕ) : ℤ) := by exact_mod_cast hl
        omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * k) (by omega)
        have h1 := hf_eq (7 * k) 0 (by omega)
        have h2 := hf_eq (7 * k + 1) 2 (by omega)
        rw [h1, h2] at hlt
        push_cast at hlt
        omega
      · intro hdis
        exfalso
        rcases hdis with h | h <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * k) (by omega)
        have h1 := hf_eq (7 * k) 0 (by omega)
        have h2 := hf_eq (7 * k + 2) 4 (by omega)
        rw [h1, h2] at hlt
        push_cast at hlt
        omega
      · intro hdis
        exfalso
        rcases hdis with h | h <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * k) (by omega)
        have h1 := hf_eq (7 * k) 0 (by omega)
        have h2 := hf_eq (7 * k + 3) 6 (by omega)
        rw [h1, h2] at hlt
        push_cast at hlt
        omega
      · intro hdis
        exfalso
        rcases hdis with h | h <;> omega
    · constructor
      · intro _
        right
        omega
      · intro _ l hl
        have hjv := hf_eq (7 * k + 4) 1 (by omega)
        by_cases hcase : l = 7 * k + 3
        · subst hcase
          have hlv := hf_eq (7 * k + 3) 6 (by omega)
          omega
        · have hlb := hf_le l
          have hlZ : (l : ℤ) ≤ ((7 * k + 2 : ℕ) : ℤ) := by exact_mod_cast (show l ≤ 7 * k + 2 by omega)
          omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * k + 4) (by omega)
        have h1 := hf_eq (7 * k + 4) 1 (by omega)
        have h2 := hf_eq (7 * k + 5) 3 (by omega)
        rw [h1, h2] at hlt
        push_cast at hlt
        omega
      · intro hdis
        exfalso
        rcases hdis with h | h <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * k + 4) (by omega)
        have h1 := hf_eq (7 * k + 4) 1 (by omega)
        have h2 := hf_eq (7 * k + 6) 5 (by omega)
        rw [h1, h2] at hlt
        push_cast at hlt
        omega
      · intro hdis
        exfalso
        rcases hdis with h | h <;> omega
  have hcount7 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 4) (7 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have q0 : (7 * k) % 7 = 0 := by omega
      have q1 : ¬ ((7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 4) := by omega
      have q2 : ¬ ((7 * k + 2) % 7 = 0 ∨ (7 * k + 2) % 7 = 4) := by omega
      have q3 : ¬ ((7 * k + 3) % 7 = 0 ∨ (7 * k + 3) % 7 = 4) := by omega
      have q4 : (7 * k + 4) % 7 = 4 := by omega
      have q5 : ¬ ((7 * k + 5) % 7 = 0 ∨ (7 * k + 5) % 7 = 4) := by omega
      have q6 : ¬ ((7 * k + 6) % 7 = 0 ∨ (7 * k + 6) % 7 = 4) := by omega
      have heq : 7 * (k + 1) = 7 * k + 6 + 1 := by ring
      rw [heq]
      simp [Nat.count_succ, ih, q0, q1, q2, q3, q4, q5, q6] <;> omega
  have hcount4 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 4) (7 * k + 4) = 2 * k + 1 := by
    intro k
    have q0 : (7 * k) % 7 = 0 := by omega
    have q1 : ¬ ((7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 4) := by omega
    have q2 : ¬ ((7 * k + 2) % 7 = 0 ∨ (7 * k + 2) % 7 = 4) := by omega
    have q3 : ¬ ((7 * k + 3) % 7 = 0 ∨ (7 * k + 3) % 7 = 4) := by omega
    have h7 := hcount7 k
    simp [Nat.count_succ, h7, q0, q1, q2, q3] <;> omega
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j => ∀ l < j, P13768633281369087541.f1 l < P13768633281369087541.f1 j) (2 * k) = 7 * k := by
    intro k
    have hpos : (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * k) := Or.inl (by omega)
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * k)) = 7 * k := Nat.nth_count hpos
    rw [hcount7 k] at h
    simp only [hP]
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j => ∀ l < j, P13768633281369087541.f1 l < P13768633281369087541.f1 j) (2 * k + 1) = 7 * k + 4 := by
    intro k
    have hpos : (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * k + 4) := Or.inr (by omega)
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * k + 4)) = 7 * k + 4 := Nat.nth_count hpos
    rw [hcount4 k] at h
    simp only [hP]
    exact h
  have hfval7 : ∀ k : ℕ, P13768633281369087541.f1 (7 * k) = ((7 * k : ℕ) : ℤ) + 2 := by
    intro k
    have hm : (2 * (7 * k)) % 7 = 0 := by omega
    simp only [P13768633281369087541.f1, SequenceMachineLib.memo_apply, hm, Nat.cast_zero, sub_zero]
  have hfval74 : ∀ k : ℕ, P13768633281369087541.f1 (7 * k + 4) = ((7 * k + 4 : ℕ) : ℤ) + 2 - 1 := by
    intro k
    have hm : (2 * (7 * k + 4)) % 7 = 1 := by omega
    simp only [P13768633281369087541.f1, SequenceMachineLib.memo_apply, hm, Nat.cast_one]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn]
    have hfloor : ⌊(2 * (k : ℚ) + 1) / 2⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P13768633281369087541.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_even, hfval7, A047385, A047385.P5979542889575210673.a, Nat.add_sub_cancel]
    push_cast
    rw [hfloor]
    ring
  · have hn : n = 2 * k + 1 := by omega
    rw [hn]
    have hfloor : ⌊(2 * (k : ℚ) + 1 + 1) / 2⌋ = (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P13768633281369087541.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_odd, hfval74, A047385, A047385.P5979542889575210673.a, Nat.add_sub_cancel]
    push_cast
    rw [hfloor]
    ring
