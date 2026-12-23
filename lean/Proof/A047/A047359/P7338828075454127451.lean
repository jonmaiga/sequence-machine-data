import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-(2*n)²%7]` -/
theorem A047359.P7338828075454127451.correct : A047359.P7338828075454127451.Spec := by
  intro n
  have hf_le : ∀ m : ℕ, P7338828075454127451.f1 m ≤ (m : ℤ) := by
    intro m
    simp only [P7338828075454127451.f1, SequenceMachineLib.memo_apply]
    omega
  have hfmod : ∀ k r : ℕ, (2 * (7 * k + r)) ^ 2 % 7 = (2 * r) ^ 2 % 7 := by
    intro k r
    have h : (2 * (7 * k + r)) ^ 2 = (2 * r) ^ 2 + (28 * k ^ 2 + 8 * k * r) * 7 := by
      ring
    rw [h]
    omega
  have hf_block : ∀ k r : ℕ, P7338828075454127451.f1 (7 * k + r) =
      ((7 * k + r : ℕ) : ℤ) - (((2 * r) ^ 2 % 7 : ℕ) : ℤ) := by
    intro k r
    simp only [P7338828075454127451.f1, SequenceMachineLib.memo_apply, hfmod k r]
  have hf0 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k) = ((7 * k : ℕ) : ℤ) := by
    intro k
    simpa using hf_block k 0
  have hf1 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k + 1) = ((7 * k + 1 : ℕ) : ℤ) - 4 := by
    intro k
    simpa using hf_block k 1
  have hf2 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k + 2) = ((7 * k + 2 : ℕ) : ℤ) - 2 := by
    intro k
    simpa using hf_block k 2
  have hf3 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k + 3) = ((7 * k + 3 : ℕ) : ℤ) - 1 := by
    intro k
    simpa using hf_block k 3
  have hf4 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k + 4) = ((7 * k + 4 : ℕ) : ℤ) - 1 := by
    intro k
    simpa using hf_block k 4
  have hf5 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k + 5) = ((7 * k + 5 : ℕ) : ℤ) - 2 := by
    intro k
    simpa using hf_block k 5
  have hf6 : ∀ k : ℕ, P7338828075454127451.f1 (7 * k + 6) = ((7 * k + 6 : ℕ) : ℤ) - 4 := by
    intro k
    simpa using hf_block k 6
  have hb0 : P14873890226332443488.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0
      (show 0 < [(0 : ℤ), 2, 3, 7].length by norm_num)
    simpa [P14873890226332443488.a] using h
  have hb1 : P14873890226332443488.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1
      (show 1 < [(0 : ℤ), 2, 3, 7].length by norm_num)
    simpa [P14873890226332443488.a] using h
  have hb2 : P14873890226332443488.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2
      (show 2 < [(0 : ℤ), 2, 3, 7].length by norm_num)
    simpa [P14873890226332443488.a] using h
  have hb3 : P14873890226332443488.a 3 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3
      (show 3 < [(0 : ℤ), 2, 3, 7].length by norm_num)
    simpa [P14873890226332443488.a] using h
  have hstep : ∀ m : ℕ, 4 ≤ m → P14873890226332443488.a m =
      P14873890226332443488.a (m - 1) + P14873890226332443488.a (m - 3) -
        P14873890226332443488.a (m - 4) := by
    intro m hm
    have hm' : [(0 : ℤ), 2, 3, 7].length ≤ m := by simpa using hm
    have h := @SequenceMachineLib.rec_of_le ℤ _ [(0 : ℤ), 2, 3, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m hm'
    simp only [P14873890226332443488.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hb : ∀ m : ℕ, P14873890226332443488.a m =
      ((7 * (m / 3) : ℕ) : ℤ) + (if m % 3 = 0 then 0 else if m % 3 = 1 then 2 else 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm4 : m < 4
      · interval_cases m <;> simp [hb0, hb1, hb2, hb3]
      · have hm : 4 ≤ m := by omega
        rw [hstep m hm, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
        have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hr with hm0 | hm1 | hm2
        · have h1m : (m - 1) % 3 = 2 := by omega
          have h3m : (m - 3) % 3 = 0 := by omega
          have h4m : (m - 4) % 3 = 2 := by omega
          have h1d : (m - 1) / 3 = m / 3 - 1 := by omega
          have h3d : (m - 3) / 3 = m / 3 - 1 := by omega
          have h4d : (m - 4) / 3 = m / 3 - 2 := by omega
          simp [hm0, h1m, h3m, h4m, h1d, h3d, h4d] <;> omega
        · have h1m : (m - 1) % 3 = 0 := by omega
          have h3m : (m - 3) % 3 = 1 := by omega
          have h4m : (m - 4) % 3 = 0 := by omega
          have h1d : (m - 1) / 3 = m / 3 := by omega
          have h3d : (m - 3) / 3 = m / 3 - 1 := by omega
          have h4d : (m - 4) / 3 = m / 3 - 1 := by omega
          simp [hm1, h1m, h3m, h4m, h1d, h3d, h4d] <;> omega
        · have h1m : (m - 1) % 3 = 1 := by omega
          have h3m : (m - 3) % 3 = 2 := by omega
          have h4m : (m - 4) % 3 = 1 := by omega
          have h1d : (m - 1) / 3 = m / 3 := by omega
          have h3d : (m - 3) / 3 = m / 3 - 1 := by omega
          have h4d : (m - 4) / 3 = m / 3 - 1 := by omega
          simp [hm2, h1m, h3m, h4m, h1d, h3d, h4d] <;> omega
  have hP : ∀ j : ℕ, (∀ l < j, P7338828075454127451.f1 l < P7338828075454127451.f1 j) ↔
      (j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 7 ∧ j = 7 * k + r :=
      ⟨j / 7, j % 7, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · simp only [add_zero]
      constructor
      · intro _
        left
        omega
      · intro _ l hl
        rw [hf0 k]
        have hle := hf_le l
        omega
    · constructor
      · intro h
        exfalso
        have hlt := h (7 * k) (by omega)
        rw [hf0 k, hf1 k] at hlt
        omega
      · intro h
        exfalso
        have hm : (7 * k + 1) % 7 = 1 := by omega
        rw [hm] at h
        rcases h with h | h | h <;> omega
    · constructor
      · intro h
        exfalso
        have hlt := h (7 * k) (by omega)
        rw [hf0 k, hf2 k] at hlt
        omega
      · intro h
        exfalso
        have hm : (7 * k + 2) % 7 = 2 := by omega
        rw [hm] at h
        rcases h with h | h | h <;> omega
    · constructor
      · intro _
        right
        left
        omega
      · intro _ l hl
        rw [hf3 k]
        by_cases hl2 : l = 7 * k + 2
        · subst hl2
          rw [hf2 k]
          omega
        · have hle := hf_le l
          omega
    · constructor
      · intro _
        right
        right
        omega
      · intro _ l hl
        rw [hf4 k]
        by_cases hl2 : l = 7 * k + 3
        · subst hl2
          rw [hf3 k]
          omega
        · have hle := hf_le l
          omega
    · constructor
      · intro h
        exfalso
        have hlt := h (7 * k + 4) (by omega)
        rw [hf4 k, hf5 k] at hlt
        omega
      · intro h
        exfalso
        have hm : (7 * k + 5) % 7 = 5 := by omega
        rw [hm] at h
        rcases h with h | h | h <;> omega
    · constructor
      · intro h
        exfalso
        have hlt := h (7 * k + 3) (by omega)
        rw [hf3 k, hf6 k] at hlt
        omega
      · intro h
        exfalso
        have hm : (7 * k + 6) % 7 = 6 := by omega
        rw [hm] at h
        rcases h with h | h | h <;> omega
  have hQ0 : ∀ k : ℕ, (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k) := by
    intro k
    show (7 * k) % 7 = 0 ∨ (7 * k) % 7 = 3 ∨ (7 * k) % 7 = 4
    left
    omega
  have hQ3 : ∀ k : ℕ, (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3) := by
    intro k
    show (7 * k + 3) % 7 = 0 ∨ (7 * k + 3) % 7 = 3 ∨ (7 * k + 3) % 7 = 4
    right
    left
    omega
  have hQ4 : ∀ k : ℕ, (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4) := by
    intro k
    show (7 * k + 4) % 7 = 0 ∨ (7 * k + 4) % 7 = 3 ∨ (7 * k + 4) % 7 = 4
    right
    right
    omega
  have hQ1 : ∀ k : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 1) := by
    intro k h
    have hm : (7 * k + 1) % 7 = 1 := by omega
    have h' : (7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 3 ∨ (7 * k + 1) % 7 = 4 := h
    rcases h' with h' | h' | h' <;> omega
  have hQ2 : ∀ k : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 2) := by
    intro k h
    have hm : (7 * k + 2) % 7 = 2 := by omega
    have h' : (7 * k + 2) % 7 = 0 ∨ (7 * k + 2) % 7 = 3 ∨ (7 * k + 2) % 7 = 4 := h
    rcases h' with h' | h' | h' <;> omega
  have hQ5 : ∀ k : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 5) := by
    intro k h
    have hm : (7 * k + 5) % 7 = 5 := by omega
    have h' : (7 * k + 5) % 7 = 0 ∨ (7 * k + 5) % 7 = 3 ∨ (7 * k + 5) % 7 = 4 := h
    rcases h' with h' | h' | h' <;> omega
  have hQ6 : ∀ k : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 6) := by
    intro k h
    have hm : (7 * k + 6) % 7 = 6 := by omega
    have h' : (7 * k + 6) % 7 = 0 ∨ (7 * k + 6) % 7 = 3 ∨ (7 * k + 6) % 7 = 4 := h
    rcases h' with h' | h' | h' <;> omega
  have hblock : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 7) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k) + 3 := by
    intro k
    have e7 : 7 * k + 7 = (7 * k + 6) + 1 := by ring
    have e6 : 7 * k + 6 = (7 * k + 5) + 1 := by ring
    have e5 : 7 * k + 5 = (7 * k + 4) + 1 := by ring
    have e4 : 7 * k + 4 = (7 * k + 3) + 1 := by ring
    have e3 : 7 * k + 3 = (7 * k + 2) + 1 := by ring
    have e2 : 7 * k + 2 = (7 * k + 1) + 1 := by ring
    have e1 : 7 * k + 1 = (7 * k) + 1 := by ring
    rw [e7, Nat.count_succ, e6, Nat.count_succ, e5, Nat.count_succ, e4, Nat.count_succ,
      e3, Nat.count_succ, e2, Nat.count_succ, e1, Nat.count_succ]
    simp [hQ0 k, hQ1 k, hQ2 k, hQ3 k, hQ4 k, hQ5 k, hQ6 k] <;> ring
  have hcount7 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h7 : 7 * (k + 1) = 7 * k + 7 := by ring
      rw [h7, hblock k, ih]
      ring
  have hc3 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3) = 3 * k + 1 := by
    intro k
    have e3 : 7 * k + 3 = (7 * k + 2) + 1 := by ring
    have e2 : 7 * k + 2 = (7 * k + 1) + 1 := by ring
    have e1 : 7 * k + 1 = (7 * k) + 1 := by ring
    rw [e3, Nat.count_succ, e2, Nat.count_succ, e1, Nat.count_succ]
    simp [hQ0 k, hQ1 k, hQ2 k, hcount7 k] <;> ring
  have hc4 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4) = 3 * k + 2 := by
    intro k
    have e4 : 7 * k + 4 = (7 * k + 3) + 1 := by ring
    have e3 : 7 * k + 3 = (7 * k + 2) + 1 := by ring
    have e2 : 7 * k + 2 = (7 * k + 1) + 1 := by ring
    have e1 : 7 * k + 1 = (7 * k) + 1 := by ring
    rw [e4, Nat.count_succ, e3, Nat.count_succ, e2, Nat.count_succ, e1, Nat.count_succ]
    simp [hQ0 k, hQ1 k, hQ2 k, hQ3 k, hcount7 k] <;> ring
  obtain ⟨k, s, hs, rfl⟩ : ∃ k s : ℕ, s < 3 ∧ n = 3 * k + s :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases s
  · simp only [add_zero]
    have hQnth : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * k) = 7 * k := by
      have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
          (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k)) = 7 * k :=
        Nat.nth_count (p := fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (hQ0 k)
      rw [hcount7 k] at h
      exact h
    have hnth : Nat.nth (fun j => ∀ l < j, P7338828075454127451.f1 l < P7338828075454127451.f1 j) (3 * k) = 7 * k := by
      simp only [hP]
      exact hQnth
    have hd : (3 * k) / 3 = k := by omega
    have hmd : (3 * k) % 3 = 0 := by omega
    simp only [P7338828075454127451.a, SequenceMachineLib.memo_apply, A047359, Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
    rw [hnth, hf0 k, hb (3 * k)]
    simp [hd, hmd] <;> ring
  · have hQnth : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * k + 1) = 7 * k + 3 := by
      have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
          (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3)) = 7 * k + 3 :=
        Nat.nth_count (p := fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (hQ3 k)
      rw [hc3 k] at h
      exact h
    have hnth : Nat.nth (fun j => ∀ l < j, P7338828075454127451.f1 l < P7338828075454127451.f1 j) (3 * k + 1) = 7 * k + 3 := by
      simp only [hP]
      exact hQnth
    have hd : (3 * k + 1) / 3 = k := by omega
    have hmd : (3 * k + 1) % 3 = 1 := by omega
    simp only [P7338828075454127451.a, SequenceMachineLib.memo_apply, A047359, Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
    rw [hnth, hf3 k, hb (3 * k + 1)]
    simp [hd, hmd] <;> ring
  · have hQnth : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * k + 2) = 7 * k + 4 := by
      have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
          (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4)) = 7 * k + 4 :=
        Nat.nth_count (p := fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (hQ4 k)
      rw [hc4 k] at h
      exact h
    have hnth : Nat.nth (fun j => ∀ l < j, P7338828075454127451.f1 l < P7338828075454127451.f1 j) (3 * k + 2) = 7 * k + 4 := by
      simp only [hP]
      exact hQnth
    have hd : (3 * k + 2) / 3 = k := by omega
    have hmd : (3 * k + 2) % 3 = 2 := by omega
    simp only [P7338828075454127451.a, SequenceMachineLib.memo_apply, A047359, Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
    rw [hnth, hf4 k, hb (3 * k + 2)]
    simp [hd, hmd] <;> ring
