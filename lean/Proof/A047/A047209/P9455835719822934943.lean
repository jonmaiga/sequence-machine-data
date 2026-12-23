import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+1-n²%5]` -/
theorem A047209.P9455835719822934943.correct : A047209.P9455835719822934943.Spec := by
  intro n
  have hf : ∀ j : ℕ, P9455835719822934943.f1 j = (j : ℤ) + 1 - ((j ^ 2 % 5 : ℕ) : ℤ) := by
    intro j
    simp [P9455835719822934943.f1]
  have hsq : ∀ j : ℕ, j ^ 2 % 5 = (j % 5) ^ 2 % 5 := by
    intro j
    rw [pow_two, pow_two, Nat.mul_mod]
  have hf0 : ∀ j : ℕ, j % 5 = 0 → P9455835719822934943.f1 j = (j : ℤ) + 1 := by
    intro j hj
    have e : (((0 ^ 2 % 5 : ℕ) : ℤ)) = 0 := by norm_num
    rw [hf j, hsq j, hj, e]
    ring
  have hf1 : ∀ j : ℕ, j % 5 = 1 → P9455835719822934943.f1 j = (j : ℤ) := by
    intro j hj
    have e : (((1 ^ 2 % 5 : ℕ) : ℤ)) = 1 := by norm_num
    rw [hf j, hsq j, hj, e]
    ring
  have hf2 : ∀ j : ℕ, j % 5 = 2 → P9455835719822934943.f1 j = (j : ℤ) - 3 := by
    intro j hj
    have e : (((2 ^ 2 % 5 : ℕ) : ℤ)) = 4 := by norm_num
    rw [hf j, hsq j, hj, e]
    ring
  have hf3 : ∀ j : ℕ, j % 5 = 3 → P9455835719822934943.f1 j = (j : ℤ) - 3 := by
    intro j hj
    have e : (((3 ^ 2 % 5 : ℕ) : ℤ)) = 4 := by norm_num
    rw [hf j, hsq j, hj, e]
    ring
  have hf4 : ∀ j : ℕ, j % 5 = 4 → P9455835719822934943.f1 j = (j : ℤ) := by
    intro j hj
    have e : (((4 ^ 2 % 5 : ℕ) : ℤ)) = 1 := by norm_num
    rw [hf j, hsq j, hj, e]
    ring
  have hfle : ∀ j : ℕ, P9455835719822934943.f1 j ≤ (j : ℤ) + 1 := by
    intro j
    rw [hf j]
    have hnn : (0 : ℤ) ≤ ((j ^ 2 % 5 : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
    linarith
  have hP : ∀ j : ℕ,
      (∀ l < j, P9455835719822934943.f1 l < P9455835719822934943.f1 j) ↔
        (j % 5 = 0 ∨ j % 5 = 4) := by
    intro j
    constructor
    · intro hrec
      have hmod : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
      rcases hmod with h | h | h | h | h
      · exact Or.inl h
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        rw [hf0 _ (by omega), hf1 _ h] at hlt
        have hc : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
          simp [Nat.cast_sub (show 1 ≤ j by omega)]
        rw [hc] at hlt
        linarith
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        rw [hf1 _ (by omega), hf2 _ h] at hlt
        have hc : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
          simp [Nat.cast_sub (show 1 ≤ j by omega)]
        rw [hc] at hlt
        linarith
      · exfalso
        have hlt := hrec (j - 3) (by omega)
        rw [hf0 _ (by omega), hf3 _ h] at hlt
        have hc : (((j - 3 : ℕ) : ℤ)) = (j : ℤ) - 3 := by
          simp [Nat.cast_sub (show 3 ≤ j by omega)]
        rw [hc] at hlt
        linarith
      · exact Or.inr h
    · intro hdis l hl
      have hle := hfle l
      have hlcast : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      rcases hdis with hj | hj
      · rw [hf0 j hj]
        linarith
      · rw [hf4 j hj]
        by_cases hll : l = j - 1
        · subst hll
          rw [hf3 _ (by omega)]
          have hc : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
            simp [Nat.cast_sub (show 1 ≤ j by omega)]
          rw [hc]
          linarith
        · have hcast : (l : ℤ) + 2 ≤ (j : ℤ) := by
            have htmp : (((l + 2 : ℕ) : ℤ)) ≤ (j : ℤ) := by
              exact_mod_cast (show l + 2 ≤ j by omega)
            push_cast at htmp
            linarith
          linarith
  have hcount_pair : ∀ k : ℕ,
      Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * k) = 2 * k ∧
        Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * k + 4) = 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      constructor <;> decide
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hmid : Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * (k + 1)) = 2 * (k + 1) := by
        have e : 5 * (k + 1) = (5 * k + 4) + 1 := by ring
        rw [e, Nat.count_succ,
          if_pos (show (5 * k + 4) % 5 = 0 ∨ (5 * k + 4) % 5 = 4 from Or.inr (by omega)), ih2]
        omega
      have hq0 : (5 * (k + 1)) % 5 = 0 ∨ (5 * (k + 1)) % 5 = 4 := Or.inl (by omega)
      have hnq1 : ¬ ((5 * (k + 1) + 1) % 5 = 0 ∨ (5 * (k + 1) + 1) % 5 = 4) := by
        intro h
        rcases h with h | h <;> omega
      have hnq2 : ¬ ((5 * (k + 1) + 2) % 5 = 0 ∨ (5 * (k + 1) + 2) % 5 = 4) := by
        intro h
        rcases h with h | h <;> omega
      have hnq3 : ¬ ((5 * (k + 1) + 3) % 5 = 0 ∨ (5 * (k + 1) + 3) % 5 = 4) := by
        intro h
        rcases h with h | h <;> omega
      have hc1 : Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * (k + 1) + 1) = 2 * (k + 1) + 1 := by
        rw [Nat.count_succ, if_pos hq0, hmid]
      have hc2 : Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * (k + 1) + 2) = 2 * (k + 1) + 1 := by
        rw [show 5 * (k + 1) + 2 = (5 * (k + 1) + 1) + 1 by ring, Nat.count_succ, if_neg hnq1, hc1, add_zero]
      have hc3 : Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * (k + 1) + 3) = 2 * (k + 1) + 1 := by
        rw [show 5 * (k + 1) + 3 = (5 * (k + 1) + 2) + 1 by ring, Nat.count_succ, if_neg hnq2, hc2, add_zero]
      have hc4 : Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * (k + 1) + 4) = 2 * (k + 1) + 1 := by
        rw [show 5 * (k + 1) + 4 = (5 * (k + 1) + 3) + 1 by ring, Nat.count_succ, if_neg hnq3, hc3, add_zero]
      exact ⟨hmid, hc4⟩
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (2 * k) = 5 * k := by
    intro k
    have hq : (5 * k) % 5 = 0 ∨ (5 * k) % 5 = 4 := Or.inl (by omega)
    have h : Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4)
        (Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * k)) = 5 * k :=
      Nat.nth_count hq
    rw [(hcount_pair k).1] at h
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (2 * k + 1) = 5 * k + 4 := by
    intro k
    have hq : (5 * k + 4) % 5 = 0 ∨ (5 * k + 4) % 5 = 4 := Or.inr (by omega)
    have h : Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4)
        (Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 4) (5 * k + 4)) = 5 * k + 4 :=
      Nat.nth_count hq
    rw [(hcount_pair k).2] at h
    exact h
  have hnth_rec_even : ∀ k : ℕ,
      Nat.nth (fun j => ∀ l < j, P9455835719822934943.f1 l < P9455835719822934943.f1 j) (2 * k) = 5 * k := by
    intro k
    simp only [hP]
    exact hnth_even k
  have hnth_rec_odd : ∀ k : ℕ,
      Nat.nth (fun j => ∀ l < j, P9455835719822934943.f1 l < P9455835719822934943.f1 j) (2 * k + 1) = 5 * k + 4 := by
    intro k
    simp only [hP]
    exact hnth_odd k
  have hb0 : P980479515713272986.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4] (fun n a => a (n - 2) + 5) (n := 0) (by simp)
    simpa [P980479515713272986.a] using h
  have hb1 : P980479515713272986.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4] (fun n a => a (n - 2) + 5) (n := 1) (by simp)
    simpa [P980479515713272986.a] using h
  have hb_step : ∀ N : ℕ, 2 ≤ N → P980479515713272986.a N = P980479515713272986.a (N - 2) + 5 := by
    intro N hN
    have h := SequenceMachineLib.rec_of_le [1, 4] (fun n a => a (n - 2) + 5) (n := N) (by simpa using hN)
    have hlt : N - 2 < N := by omega
    simpa [P980479515713272986.a, hlt] using h
  have hb_pair : ∀ k : ℕ,
      P980479515713272986.a (2 * k) = 5 * k + 1 ∧ P980479515713272986.a (2 * k + 1) = 5 * k + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · simpa using hb1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · have hstepv := hb_step (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 2 = 2 * k by omega, ih0] at hstepv
        rw [hstepv]
        omega
      · have hstepv := hb_step (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, ih1] at hstepv
        rw [hstepv]
        omega
  have htarget : ∀ m : ℕ, A047209 (m + 1) = (P980479515713272986.a m : ℤ) := by
    intro m
    simp [A047209]
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    rw [htarget]
    simp only [P9455835719822934943.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth_rec_even k, hf0 _ (by omega), (hb_pair k).1]
    push_cast
    ring
  · subst hk
    rw [htarget]
    simp only [P9455835719822934943.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth_rec_odd k, hf4 _ (by omega), (hb_pair k).2]
