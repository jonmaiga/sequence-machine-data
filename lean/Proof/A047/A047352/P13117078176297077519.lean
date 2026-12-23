import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-(n^5)%7]` -/
theorem A047352.P13117078176297077519.correct : A047352.P13117078176297077519.Spec := by
  intro n
  have hf_gen : ∀ k t : ℕ, t < 7 →
      P13117078176297077519.f1 (7 * k + t) =
        (7 * (k : ℤ) + (t : ℤ)) - (((t ^ 5 % 7 : ℕ)) : ℤ) := by
    intro k t ht
    have hmod1 : (7 * k + t) % 7 = t := by omega
    have hmod : (7 * k + t) ^ 5 % 7 = t ^ 5 % 7 := by
      rw [Nat.pow_mod, hmod1]
    simp only [P13117078176297077519.f1, SequenceMachineLib.memo_apply]
    rw [hmod]
    push_cast
    ring
  have hf0 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k) = 7 * (k : ℤ) := by
    intro k
    have h := hf_gen k 0 (by norm_num)
    norm_num at h
    rw [h]
  have hf1 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k + 1) = 7 * (k : ℤ) := by
    intro k
    have h := hf_gen k 1 (by norm_num)
    norm_num at h
    rw [h]
  have hf2 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k + 2) = 7 * (k : ℤ) - 2 := by
    intro k
    have h := hf_gen k 2 (by norm_num)
    norm_num at h
    rw [h]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k + 3) = 7 * (k : ℤ) - 2 := by
    intro k
    have h := hf_gen k 3 (by norm_num)
    norm_num at h
    rw [h]
    push_cast
    ring
  have hf4 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k + 4) = 7 * (k : ℤ) + 2 := by
    intro k
    have h := hf_gen k 4 (by norm_num)
    norm_num at h
    rw [h]
    push_cast
    ring
  have hf5 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k + 5) = 7 * (k : ℤ) + 2 := by
    intro k
    have h := hf_gen k 5 (by norm_num)
    norm_num at h
    rw [h]
    push_cast
    ring
  have hf6 : ∀ k : ℕ, P13117078176297077519.f1 (7 * k + 6) = 7 * (k : ℤ) := by
    intro k
    have h := hf_gen k 6 (by norm_num)
    norm_num at h
    rw [h]
  have hf_le : ∀ l : ℕ, P13117078176297077519.f1 l ≤ (l : ℤ) := by
    intro l
    simp only [P13117078176297077519.f1, SequenceMachineLib.memo_apply]
    have hnn : (0 : ℤ) ≤ (((l ^ 5 % 7 : ℕ)) : ℤ) := Int.natCast_nonneg _
    linarith
  have hP : ∀ j : ℕ,
      (∀ l < j, P13117078176297077519.f1 l < P13117078176297077519.f1 j) ↔
        (j % 7 = 0 ∨ j % 7 = 4) := by
    intro j
    obtain ⟨k, t, ht, hj⟩ : ∃ k t : ℕ, t < 7 ∧ j = 7 * k + t :=
      ⟨j / 7, j % 7, Nat.mod_lt _ (by norm_num), by omega⟩
    subst hj
    interval_cases t
    · constructor
      · intro _
        left
        omega
      · intro _ l hl
        show P13117078176297077519.f1 l < P13117078176297077519.f1 (7 * k)
        rw [hf0 k]
        have hl' : l < 7 * k := by omega
        have hcast : (l : ℤ) < 7 * (k : ℤ) := by exact_mod_cast hl'
        have hle := hf_le l
        omega
    · constructor
      · intro hall
        exfalso
        have h := hall (7 * k) (by omega)
        rw [hf0 k, hf1 k] at h
        omega
      · intro hdis
        exfalso
        have hm : (7 * k + 1) % 7 = 1 := by omega
        rw [hm] at hdis
        norm_num at hdis
    · constructor
      · intro hall
        exfalso
        have h := hall (7 * k) (by omega)
        rw [hf0 k, hf2 k] at h
        omega
      · intro hdis
        exfalso
        have hm : (7 * k + 2) % 7 = 2 := by omega
        rw [hm] at hdis
        norm_num at hdis
    · constructor
      · intro hall
        exfalso
        have h := hall (7 * k) (by omega)
        rw [hf0 k, hf3 k] at h
        omega
      · intro hdis
        exfalso
        have hm : (7 * k + 3) % 7 = 3 := by omega
        rw [hm] at hdis
        norm_num at hdis
    · constructor
      · intro _
        right
        omega
      · intro _ l hl
        obtain ⟨q, s, hs, hl_eq⟩ : ∃ q s : ℕ, s < 7 ∧ l = 7 * q + s :=
          ⟨l / 7, l % 7, Nat.mod_lt _ (by norm_num), by omega⟩
        subst hl_eq
        interval_cases s
        · simp only [add_zero]
          rw [hf0 q, hf4 k]
          omega
        · rw [hf1 q, hf4 k]
          omega
        · rw [hf2 q, hf4 k]
          omega
        · rw [hf3 q, hf4 k]
          omega
        · rw [hf4 q, hf4 k]
          omega
        · rw [hf5 q, hf4 k]
          omega
        · rw [hf6 q, hf4 k]
          omega
    · constructor
      · intro hall
        exfalso
        have h := hall (7 * k + 4) (by omega)
        rw [hf4 k, hf5 k] at h
        omega
      · intro hdis
        exfalso
        have hm : (7 * k + 5) % 7 = 5 := by omega
        rw [hm] at hdis
        norm_num at hdis
    · constructor
      · intro hall
        exfalso
        have h := hall (7 * k) (by omega)
        rw [hf0 k, hf6 k] at h
        omega
      · intro hdis
        exfalso
        have hm : (7 * k + 6) % 7 = 6 := by omega
        rw [hm] at hdis
        norm_num at hdis
  have hcount7 : ∀ m : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m) = 2 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 : ((7 * m) % 7 = 0 ∨ (7 * m) % 7 = 4) := Or.inl (by omega)
      have h1 : ¬((7 * m + 1) % 7 = 0 ∨ (7 * m + 1) % 7 = 4) := by
        have hm : (7 * m + 1) % 7 = 1 := by omega
        rw [hm]
        norm_num
      have h2 : ¬((7 * m + 2) % 7 = 0 ∨ (7 * m + 2) % 7 = 4) := by
        have hm : (7 * m + 2) % 7 = 2 := by omega
        rw [hm]
        norm_num
      have h3 : ¬((7 * m + 3) % 7 = 0 ∨ (7 * m + 3) % 7 = 4) := by
        have hm : (7 * m + 3) % 7 = 3 := by omega
        rw [hm]
        norm_num
      have h4 : ((7 * m + 4) % 7 = 0 ∨ (7 * m + 4) % 7 = 4) := Or.inr (by omega)
      have h5 : ¬((7 * m + 5) % 7 = 0 ∨ (7 * m + 5) % 7 = 4) := by
        have hm : (7 * m + 5) % 7 = 5 := by omega
        rw [hm]
        norm_num
      have h6 : ¬((7 * m + 6) % 7 = 0 ∨ (7 * m + 6) % 7 = 4) := by
        have hm : (7 * m + 6) % 7 = 6 := by omega
        rw [hm]
        norm_num
      have c1 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 1) = 2 * m + 1 := by
        rw [Nat.count_succ, ih]
        simp [h0]
      have c2 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 2) = 2 * m + 1 := by
        rw [show 7 * m + 2 = (7 * m + 1) + 1 by ring, Nat.count_succ, c1]
        simp [h1]
      have c3 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 3) = 2 * m + 1 := by
        rw [show 7 * m + 3 = (7 * m + 2) + 1 by ring, Nat.count_succ, c2]
        simp [h2]
      have c4 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 4) = 2 * m + 1 := by
        rw [show 7 * m + 4 = (7 * m + 3) + 1 by ring, Nat.count_succ, c3]
        simp [h3]
      have c5 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 5) = 2 * m + 2 := by
        rw [show 7 * m + 5 = (7 * m + 4) + 1 by ring, Nat.count_succ, c4]
        simp [h4]
      have c6 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 6) = 2 * m + 2 := by
        rw [show 7 * m + 6 = (7 * m + 5) + 1 by ring, Nat.count_succ, c5]
        simp [h5]
      have c7 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 7) = 2 * m + 2 := by
        rw [show 7 * m + 7 = (7 * m + 6) + 1 by ring, Nat.count_succ, c6]
        simp [h6]
      rw [show 7 * (m + 1) = 7 * m + 7 by ring, c7]
      ring
  have hcount4 : ∀ m : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 4) = 2 * m + 1 := by
    intro m
    have h0 : ((7 * m) % 7 = 0 ∨ (7 * m) % 7 = 4) := Or.inl (by omega)
    have h1 : ¬((7 * m + 1) % 7 = 0 ∨ (7 * m + 1) % 7 = 4) := by
      have hm : (7 * m + 1) % 7 = 1 := by omega
      rw [hm]
      norm_num
    have h2 : ¬((7 * m + 2) % 7 = 0 ∨ (7 * m + 2) % 7 = 4) := by
      have hm : (7 * m + 2) % 7 = 2 := by omega
      rw [hm]
      norm_num
    have h3 : ¬((7 * m + 3) % 7 = 0 ∨ (7 * m + 3) % 7 = 4) := by
      have hm : (7 * m + 3) % 7 = 3 := by omega
      rw [hm]
      norm_num
    have c1 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 1) = 2 * m + 1 := by
      rw [Nat.count_succ, hcount7 m]
      simp [h0]
    have c2 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 2) = 2 * m + 1 := by
      rw [show 7 * m + 2 = (7 * m + 1) + 1 by ring, Nat.count_succ, c1]
      simp [h1]
    have c3 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 3) = 2 * m + 1 := by
      rw [show 7 * m + 3 = (7 * m + 2) + 1 by ring, Nat.count_succ, c2]
      simp [h2]
    have c4 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 4) = 2 * m + 1 := by
      rw [show 7 * m + 4 = (7 * m + 3) + 1 by ring, Nat.count_succ, c3]
      simp [h3]
    exact c4
  have hnth_even : ∀ m : ℕ,
      Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (2 * m) = 7 * m := by
    intro m
    have hQ : ((7 * m) % 7 = 0 ∨ (7 * m) % 7 = 4) := Or.inl (by omega)
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m)) = 7 * m :=
      Nat.nth_count hQ
    rw [hcount7 m] at h
    exact h
  have hnth_odd : ∀ m : ℕ,
      Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (2 * m + 1) = 7 * m + 4 := by
    intro m
    have hQ : ((7 * m + 4) % 7 = 0 ∨ (7 * m + 4) % 7 = 4) := Or.inr (by omega)
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (7 * m + 4)) = 7 * m + 4 :=
      Nat.nth_count hQ
    rw [hcount4 m] at h
    exact h
  have hb0 : P16406665835080388334.a 0 = 0 := by
    simp only [P16406665835080388334.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [(0 : ℤ)].length by simp)]
    simp
  have hb_succ : ∀ k : ℕ, P16406665835080388334.a (k + 1) =
      7 * (((k + 1 : ℕ)) : ℤ) - 5 - P16406665835080388334.a k := by
    intro k
    have hlen : [(0 : ℤ)].length ≤ k + 1 := by simp
    simp only [P16406665835080388334.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [show k + 1 - 1 = k by omega, if_pos (show k < k + 1 by omega)]
    push_cast
    ring
  have hb : ∀ m : ℕ, P16406665835080388334.a (2 * m) = 7 * (m : ℤ) ∧
      P16406665835080388334.a (2 * m + 1) = 7 * (m : ℤ) + 2 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [hb0]
      · have h := hb_succ 0
        rw [hb0] at h
        simpa using h
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have h_even : P16406665835080388334.a (2 * (m + 1)) = 7 * ((m + 1 : ℕ) : ℤ) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, hb_succ (2 * m + 1), ih1]
        push_cast
        ring
      have h_odd : P16406665835080388334.a (2 * (m + 1) + 1) =
          7 * ((m + 1 : ℕ) : ℤ) + 2 := by
        rw [show 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 by ring, hb_succ (2 * (m + 1)), h_even]
        push_cast
        ring
      exact ⟨by push_cast; push_cast at h_even; exact h_even,
        by push_cast; push_cast at h_odd; exact h_odd⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have hL : P13117078176297077519.a (2 * m) = 7 * (m : ℤ) := by
      simp only [P13117078176297077519.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      rw [show Nat.nth (fun j => ∀ l < j,
          P13117078176297077519.f1 l < P13117078176297077519.f1 j) (2 * m) =
        Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (2 * m) by simp only [hP],
        hnth_even m, hf0 m]
    have hR : A047352 (2 * m + 1) = 7 * (m : ℤ) := by
      show P16406665835080388334.a (2 * m) = 7 * (m : ℤ)
      exact (hb m).1
    rw [hL, hR]
  · have hn : n = 2 * m + 1 := hm
    subst hn
    have hL : P13117078176297077519.a (2 * m + 1) = 7 * (m : ℤ) + 2 := by
      simp only [P13117078176297077519.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      rw [show Nat.nth (fun j => ∀ l < j,
          P13117078176297077519.f1 l < P13117078176297077519.f1 j) (2 * m + 1) =
        Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 4) (2 * m + 1) by simp only [hP],
        hnth_odd m, hf4 m]
    have hR : A047352 (2 * m + 1 + 1) = 7 * (m : ℤ) + 2 := by
      show P16406665835080388334.a (2 * m + 1) = 7 * (m : ℤ) + 2
      exact (hb m).2
    rw [hL, hR]
