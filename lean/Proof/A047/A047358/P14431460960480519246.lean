import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, A215036(n+1))]` -/
theorem A047358.P14431460960480519246.correct : A047358.P14431460960480519246.Spec := by
  have hb_rec : ∀ k, 3 ≤ k → A215036.P14806354982836550511.a k =
      A215036.P14806354982836550511.a (k - 2) := by
    intro k hk
    have hlen : ([2, 1, 0] : List ℕ).length ≤ k := by simpa using hk
    simp only [A215036.P14806354982836550511.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have hlt : k - 2 < k := by omega
    simp [hlt]
  have hb0 : A215036.P14806354982836550511.a 0 = 2 := by
    have hlen : (0 : ℕ) < ([2, 1, 0] : List ℕ).length := by decide
    simp only [A215036.P14806354982836550511.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen]
    first
      | rfl
      | decide
      | simp
  have hb1 : A215036.P14806354982836550511.a 1 = 1 := by
    have hlen : (1 : ℕ) < ([2, 1, 0] : List ℕ).length := by decide
    simp only [A215036.P14806354982836550511.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen]
    first
      | rfl
      | decide
      | simp
  have hb2 : A215036.P14806354982836550511.a 2 = 0 := by
    have hlen : (2 : ℕ) < ([2, 1, 0] : List ℕ).length := by decide
    simp only [A215036.P14806354982836550511.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen]
    first
      | rfl
      | decide
      | simp
  have hb_form : ∀ k, A215036.P14806354982836550511.a k =
      if k = 0 then 2 else if k % 2 = 1 then 1 else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk3 : k < 3
      · interval_cases k <;> simp [hb0, hb1, hb2]
      · have hk3' : 3 ≤ k := by omega
        rw [hb_rec k hk3', ih (k - 2) (by omega)]
        have hne : k ≠ 0 := by omega
        have hne2 : k - 2 ≠ 0 := by omega
        have hmod : (k - 2) % 2 = k % 2 := by omega
        rw [if_neg hne2, if_neg hne, hmod]
  have hf : ∀ j, P14431460960480519246.f1 j =
      Int.gcd 6 ((A215036.P14806354982836550511.a j : ℕ) : ℤ) := by
    intro j
    simp only [P14431460960480519246.f1, SequenceMachineLib.memo_apply,
      A215036, Nat.add_sub_cancel]
  have hf0 : P14431460960480519246.f1 0 = 2 := by
    rw [hf 0, hb0]
    first
      | decide
      | rfl
      | simp
      | norm_num
  have hf1 : P14431460960480519246.f1 1 = 1 := by
    rw [hf 1, hb1]
    first
      | decide
      | rfl
      | simp
      | norm_num
  have hf_pair : ∀ n, 2 ≤ n →
      P14431460960480519246.f1 (n - 1) + P14431460960480519246.f1 n = 7 := by
    intro n hn
    rw [hf (n - 1), hf n, hb_form (n - 1), hb_form n]
    have hne1 : n - 1 ≠ 0 := by omega
    have hne2 : n ≠ 0 := by omega
    rw [if_neg hne1, if_neg hne2]
    by_cases hodd : n % 2 = 1
    · have hm1 : ¬ (n - 1) % 2 = 1 := by omega
      rw [if_neg hm1, if_pos hodd]
      first
        | decide
        | (simp; norm_num)
        | norm_num [Int.gcd]
    · have hm1 : (n - 1) % 2 = 1 := by omega
      rw [if_pos hm1, if_neg hodd]
      first
        | decide
        | (simp; norm_num)
        | norm_num [Int.gcd]
  have hd0 : A047358.P8198623027972847726.a 0 = 2 := by
    have hlen : (0 : ℕ) < [(2 : ℤ)].length := by decide
    simp only [A047358.P8198623027972847726.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen]
    first
      | rfl
      | decide
      | simp
  have hd_rec : ∀ k, 1 ≤ k → A047358.P8198623027972847726.a k =
      7 * ((k : ℤ) + 1) - A047358.P8198623027972847726.a (k - 1) - 9 := by
    intro k hk
    have hlen : [(2 : ℤ)].length ≤ k := by simpa using hk
    simp only [A047358.P8198623027972847726.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have hlt : k - 1 < k := by omega
    simp [hlt]
  have hd1 : A047358.P8198623027972847726.a 1 = 3 := by
    have h := hd_rec 1 (by norm_num)
    rw [show (1 : ℕ) - 1 = 0 by norm_num, hd0] at h
    push_cast at h
    omega
  have hd_step2 : ∀ m, A047358.P8198623027972847726.a (m + 2) =
      A047358.P8198623027972847726.a m + 7 := by
    intro m
    have h1 := hd_rec (m + 2) (by omega)
    have h2 := hd_rec (m + 1) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at h1
    rw [show m + 1 - 1 = m by omega] at h2
    push_cast at h1 h2
    omega
  have hstepS : ∀ m, P14431460960480519246.a (m + 1) =
      P14431460960480519246.a m + P14431460960480519246.f1 (m + 1) := by
    intro m
    simp only [P14431460960480519246.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hS2 : ∀ m, P14431460960480519246.a (m + 2) =
      P14431460960480519246.a m + 7 := by
    intro m
    have h1 := hstepS (m + 1)
    have h2 := hstepS m
    have hp := hf_pair (m + 2) (by omega)
    rw [show m + 1 + 1 = m + 2 by omega] at h1
    rw [show m + 2 - 1 = m + 1 by omega] at hp
    omega
  have ha0 : P14431460960480519246.a 0 = 2 := by
    simp [P14431460960480519246.a, hf0]
  have ha1 : P14431460960480519246.a 1 = 3 := by
    simp [P14431460960480519246.a, Finset.sum_range_succ, hf0, hf1]
  have key : ∀ n, (P14431460960480519246.a n : ℤ) =
      A047358.P8198623027972847726.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hcases : n = 0 ∨ n = 1 ∨ ∃ m, n = m + 2 := by
        by_cases h0 : n = 0
        · exact Or.inl h0
        by_cases h1 : n = 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨n - 2, by omega⟩)
      rcases hcases with rfl | rfl | ⟨m, rfl⟩
      · rw [ha0, hd0]
        norm_num
      · rw [ha1, hd1]
        norm_num
      · have ih_m := ih m (by omega)
        rw [hS2 m, hd_step2 m]
        push_cast
        omega
  intro n
  simp only [A047358, Nat.add_sub_cancel]
  exact key n
