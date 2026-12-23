import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-n²%6]` -/
theorem A047233.P4316742478338284762.correct : A047233.P4316742478338284762.Spec := by
  have hf_eq : ∀ j : ℕ, P4316742478338284762.f1 j = (j : ℤ) - (((j % 6) ^ 2 % 6 : ℕ) : ℤ) := by
    intro j
    have hmod : j ^ 2 % 6 = (j % 6) ^ 2 % 6 := by
      rw [Nat.pow_mod]
    simp only [P4316742478338284762.f1, SequenceMachineLib.memo_apply, hmod]
  have hf0 : ∀ j : ℕ, j % 6 = 0 → P4316742478338284762.f1 j = (j : ℤ) := by
    intro j hj
    rw [hf_eq j, hj]
    norm_num
  have hf1 : ∀ j : ℕ, j % 6 = 1 → P4316742478338284762.f1 j = (j : ℤ) - 1 := by
    intro j hj
    rw [hf_eq j, hj]
    norm_num
  have hf2 : ∀ j : ℕ, j % 6 = 2 → P4316742478338284762.f1 j = (j : ℤ) - 4 := by
    intro j hj
    rw [hf_eq j, hj]
    norm_num
  have hf3 : ∀ j : ℕ, j % 6 = 3 → P4316742478338284762.f1 j = (j : ℤ) - 3 := by
    intro j hj
    rw [hf_eq j, hj]
    norm_num
  have hf4 : ∀ j : ℕ, j % 6 = 4 → P4316742478338284762.f1 j = (j : ℤ) - 4 := by
    intro j hj
    rw [hf_eq j, hj]
    norm_num
  have hf5 : ∀ j : ℕ, j % 6 = 5 → P4316742478338284762.f1 j = (j : ℤ) - 1 := by
    intro j hj
    rw [hf_eq j, hj]
    norm_num
  have hf_le : ∀ j : ℕ, P4316742478338284762.f1 j ≤ (j : ℤ) := by
    intro j
    rw [hf_eq j]
    have hnonneg : (0 : ℤ) ≤ (((j % 6) ^ 2 % 6 : ℕ) : ℤ) := by
      exact_mod_cast Nat.zero_le _
    linarith
  have hP : ∀ j : ℕ, (∀ l < j, P4316742478338284762.f1 l < P4316742478338284762.f1 j) ↔ (j % 6 = 0 ∨ j % 6 = 5) := by
    intro j
    constructor
    · intro hlt
      by_contra hcon
      push_neg at hcon
      have hr : j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 := by
        have hlt6 : j % 6 < 6 := Nat.mod_lt j (by norm_num)
        omega
      rcases hr with hr | hr | hr | hr
      · have h1 := hlt (j - 1) (by omega)
        rw [hf0 (j - 1) (by omega), hf1 j hr] at h1
        have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hcast] at h1
        linarith
      · have h1 := hlt (j - 2) (by omega)
        rw [hf0 (j - 2) (by omega), hf2 j hr] at h1
        have hcast : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
        rw [hcast] at h1
        linarith
      · have h1 := hlt (j - 3) (by omega)
        rw [hf0 (j - 3) (by omega), hf3 j hr] at h1
        have hcast : ((j - 3 : ℕ) : ℤ) = (j : ℤ) - 3 := by omega
        rw [hcast] at h1
        linarith
      · have h1 := hlt (j - 4) (by omega)
        rw [hf0 (j - 4) (by omega), hf4 j hr] at h1
        have hcast : ((j - 4 : ℕ) : ℤ) = (j : ℤ) - 4 := by omega
        rw [hcast] at h1
        linarith
    · intro hq l hl
      rcases hq with h0 | h5
      · rw [hf0 j h0]
        calc P4316742478338284762.f1 l ≤ (l : ℤ) := hf_le l
          _ < (j : ℤ) := by exact_mod_cast hl
      · rw [hf5 j h5]
        by_cases hl1 : l = j - 1
        · subst hl1
          rw [hf4 (j - 1) (by omega)]
          have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
          rw [hcast]
          linarith
        · have hle : P4316742478338284762.f1 l ≤ (l : ℤ) := hf_le l
          have hlt2 : (l : ℤ) < (j : ℤ) - 1 := by omega
          linarith
  have hq0 : ∀ k : ℕ, (6 * k) % 6 = 0 ∨ (6 * k) % 6 = 5 := fun k => Or.inl (by omega)
  have hq5 : ∀ k : ℕ, (6 * k + 5) % 6 = 0 ∨ (6 * k + 5) % 6 = 5 := fun k => Or.inr (by omega)
  have hnq1 : ∀ k : ℕ, ¬ ((6 * k + 1) % 6 = 0 ∨ (6 * k + 1) % 6 = 5) := by
    intro k h
    rcases h with h | h <;> omega
  have hnq2 : ∀ k : ℕ, ¬ ((6 * k + 2) % 6 = 0 ∨ (6 * k + 2) % 6 = 5) := by
    intro k h
    rcases h with h | h <;> omega
  have hnq3 : ∀ k : ℕ, ¬ ((6 * k + 3) % 6 = 0 ∨ (6 * k + 3) % 6 = 5) := by
    intro k h
    rcases h with h | h <;> omega
  have hnq4 : ∀ k : ℕ, ¬ ((6 * k + 4) % 6 = 0 ∨ (6 * k + 4) % 6 = 5) := by
    intro k h
    rcases h with h | h <;> omega
  have s0 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 1) = Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k) + 1 := by
    intro k
    rw [Nat.count_succ, if_pos (hq0 k)]
  have s1 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 2) = Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 1) := by
    intro k
    rw [show 6 * k + 2 = (6 * k + 1) + 1 by ring, Nat.count_succ, if_neg (hnq1 k), add_zero]
  have s2 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 3) = Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 2) := by
    intro k
    rw [show 6 * k + 3 = (6 * k + 2) + 1 by ring, Nat.count_succ, if_neg (hnq2 k), add_zero]
  have s3 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 4) = Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 3) := by
    intro k
    rw [show 6 * k + 4 = (6 * k + 3) + 1 by ring, Nat.count_succ, if_neg (hnq3 k), add_zero]
  have s4 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 5) = Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 4) := by
    intro k
    rw [show 6 * k + 5 = (6 * k + 4) + 1 by ring, Nat.count_succ, if_neg (hnq4 k), add_zero]
  have s5 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 6) = Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 5) + 1 := by
    intro k
    rw [show 6 * k + 6 = (6 * k + 5) + 1 by ring, Nat.count_succ, if_pos (hq5 k)]
  have hcount6 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 6 * (k + 1) = 6 * k + 6 by ring, s5 k, s4 k, s3 k, s2 k, s1 k, s0 k, ih]
      ring
  have hcount5 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 5) = 2 * k + 1 := by
    intro k
    rw [s4 k, s3 k, s2 k, s1 k, s0 k, hcount6 k]
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (2 * k) = 6 * k := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k)) = 6 * k := Nat.nth_count (hq0 k)
    rw [hcount6 k] at h
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (2 * k + 1) = 6 * k + 5 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (Nat.count (fun j : ℕ => j % 6 = 0 ∨ j % 6 = 5) (6 * k + 5)) = 6 * k + 5 := Nat.nth_count (hq5 k)
    rw [hcount5 k] at h
    exact h
  have ha_even : ∀ k : ℕ, P4316742478338284762.a (2 * k) = 6 * (k : ℤ) := by
    intro k
    simp only [P4316742478338284762.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    have hnth : Nat.nth (fun j : ℕ => ∀ l < j, P4316742478338284762.f1 l < P4316742478338284762.f1 j) (2 * k) = 6 * k := by
      simp only [hP]
      exact hnth_even k
    rw [hnth, hf0 (6 * k) (by omega)]
    simp
  have ha_odd : ∀ k : ℕ, P4316742478338284762.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    simp only [P4316742478338284762.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    have hnth : Nat.nth (fun j : ℕ => ∀ l < j, P4316742478338284762.f1 l < P4316742478338284762.f1 j) (2 * k + 1) = 6 * k + 5 := by
      simp only [hP]
      exact hnth_odd k
    rw [hnth, hf5 (6 * k + 5) (by omega)]
    push_cast
    ring
  have hB0 : A047233.P16963656262737619274.a 0 = 0 := by
    simp only [A047233.P16963656262737619274.a]
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)] (fun m a => (6 * (m + 1) : ℤ) - a (m - 1) - 8) (n := 0) (by simp)
    simpa using h
  have hBsucc : ∀ n : ℕ, A047233.P16963656262737619274.a (n + 1) = 6 * (n : ℤ) + 4 - A047233.P16963656262737619274.a n := by
    intro n
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)] (fun m a => (6 * (m + 1) : ℤ) - a (m - 1) - 8) (show [(0 : ℤ)].length ≤ n + 1 by simp)
    simp only [A047233.P16963656262737619274.a]
    rw [h]
    dsimp only []
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hBform : ∀ k : ℕ, A047233.P16963656262737619274.a (2 * k) = 6 * (k : ℤ) ∧ A047233.P16963656262737619274.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [hB0]
      · simpa [hB0] using hBsucc 0
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047233.P16963656262737619274.a (2 * (k + 1)) = 6 * ((k + 1 : ℕ) : ℤ) := by
        have h := hBsucc (2 * k + 1)
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, h, ih1]
        push_cast
        ring
      refine ⟨heven, ?_⟩
      rw [hBsucc (2 * (k + 1)), heven]
      push_cast
      ring
  intro n
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    rw [ha_even k]
    simp only [A047233]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, (hBform k).1]
  · subst hk
    rw [ha_odd k]
    simp only [A047233]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, (hBform k).2]
