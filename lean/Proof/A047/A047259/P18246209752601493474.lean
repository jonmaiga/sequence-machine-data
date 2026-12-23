import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n/gcd(6, 2*n)]` -/
theorem A047259.P18246209752601493474.correct : A047259.P18246209752601493474.Spec := by
  intro n
  have hb0val : A047259.P9768234234403488961.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 4, 5] (fun n a => a (n - 3) + 6) (n := 0) (by simp)
    simpa [A047259.P9768234234403488961.a] using h
  have hb1val : A047259.P9768234234403488961.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 4, 5] (fun n a => a (n - 3) + 6) (n := 1) (by simp)
    simpa [A047259.P9768234234403488961.a] using h
  have hb2val : A047259.P9768234234403488961.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 4, 5] (fun n a => a (n - 3) + 6) (n := 2) (by simp)
    simpa [A047259.P9768234234403488961.a] using h
  have hb_rec : ∀ n, 3 ≤ n → A047259.P9768234234403488961.a n = A047259.P9768234234403488961.a (n - 3) + 6 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 4, 5] (fun n a => a (n - 3) + 6) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simp only [A047259.P9768234234403488961.a]
    rw [h]
    simp [hlt]
  have Hb0 : ∀ k, A047259.P9768234234403488961.a (3 * k) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => simpa using hb0val
    | succ k ih =>
      show A047259.P9768234234403488961.a (3 * (k + 1)) = 6 * (k + 1) + 1
      have h := hb_rec (3 * (k + 1)) (by omega)
      have e : 3 * (k + 1) - 3 = 3 * k := by omega
      rw [e, ih] at h
      rw [h]
      ring
  have Hb1 : ∀ k, A047259.P9768234234403488961.a (3 * k + 1) = 6 * k + 4 := by
    intro k
    induction k with
    | zero => simpa using hb1val
    | succ k ih =>
      show A047259.P9768234234403488961.a (3 * (k + 1) + 1) = 6 * (k + 1) + 4
      have h := hb_rec (3 * (k + 1) + 1) (by omega)
      have e : 3 * (k + 1) + 1 - 3 = 3 * k + 1 := by omega
      rw [e, ih] at h
      rw [h]
      ring
  have Hb2 : ∀ k, A047259.P9768234234403488961.a (3 * k + 2) = 6 * k + 5 := by
    intro k
    induction k with
    | zero => simpa using hb2val
    | succ k ih =>
      show A047259.P9768234234403488961.a (3 * (k + 1) + 2) = 6 * (k + 1) + 5
      have h := hb_rec (3 * (k + 1) + 2) (by omega)
      have e : 3 * (k + 1) + 2 - 3 = 3 * k + 2 := by omega
      rw [e, ih] at h
      rw [h]
      ring
  have hgcd_div : ∀ j, 3 ∣ j → Nat.gcd 6 (2 * j) = 6 := by
    intro j hj
    obtain ⟨t, ht⟩ := hj
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left 6 (2 * j)
    · apply Nat.dvd_gcd dvd_rfl
      rw [ht]
      have e : 2 * (3 * t) = 6 * t := by ring
      rw [e]
      exact dvd_mul_right 6 t
  have hgcd_not : ∀ j, ¬ 3 ∣ j → Nat.gcd 6 (2 * j) = 2 := by
    intro j hj
    have hmod : j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hmod with hm | hm
    · have e : 2 * j = 6 * (j / 3) + 2 := by omega
      rw [e]
      apply Nat.dvd_antisymm
      · have h1 := Nat.gcd_dvd_left 6 (6 * (j / 3) + 2)
        have h2 : Nat.gcd 6 (6 * (j / 3) + 2) ∣ 6 * (j / 3) := dvd_mul_of_dvd_left h1 _
        have h3 := Nat.gcd_dvd_right 6 (6 * (j / 3) + 2)
        have hsub : Nat.gcd 6 (6 * (j / 3) + 2) ∣ (6 * (j / 3) + 2) - 6 * (j / 3) := Nat.dvd_sub h3 h2
        have esub : (6 * (j / 3) + 2) - 6 * (j / 3) = 2 := by omega
        rw [esub] at hsub
        exact hsub
      · apply Nat.dvd_gcd (by norm_num)
        exact ⟨3 * (j / 3) + 1, by ring⟩
    · have e : 2 * j = 6 * (j / 3) + 4 := by omega
      rw [e]
      apply Nat.dvd_antisymm
      · have h1 := Nat.gcd_dvd_left 6 (6 * (j / 3) + 4)
        have h2 : Nat.gcd 6 (6 * (j / 3) + 4) ∣ 6 * (j / 3) := dvd_mul_of_dvd_left h1 _
        have h3 := Nat.gcd_dvd_right 6 (6 * (j / 3) + 4)
        have hsub : Nat.gcd 6 (6 * (j / 3) + 4) ∣ (6 * (j / 3) + 4) - 6 * (j / 3) := Nat.dvd_sub h3 h2
        have esub : (6 * (j / 3) + 4) - 6 * (j / 3) = 4 := by omega
        rw [esub] at hsub
        have hsub2 : Nat.gcd 6 (6 * (j / 3) + 4) ∣ 6 - 4 := Nat.dvd_sub h1 hsub
        have esub2 : 6 - 4 = 2 := by omega
        rw [esub2] at hsub2
        exact hsub2
      · apply Nat.dvd_gcd (by norm_num)
        exact ⟨3 * (j / 3) + 2, by ring⟩
  have hf1_eq : ∀ j, A047259.P18246209752601493474.f1 j = if 3 ∣ j then (j : ℚ) / 6 else (j : ℚ) / 2 := by
    intro j
    by_cases hj : 3 ∣ j
    · simp [A047259.P18246209752601493474.f1, hj, hgcd_div j hj]
    · simp [A047259.P18246209752601493474.f1, hj, hgcd_not j hj]
  have nth_eq_of : ∀ N M : ℕ, (N : ℚ) < A047259.P18246209752601493474.f1 M → (∀ j, j < M → ¬ (N : ℚ) < A047259.P18246209752601493474.f1 j) → SequenceMachineLib.nth (fun j => (N : ℚ) < A047259.P18246209752601493474.f1 j) 0 = M := by
    intro N M hp hpmin
    have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((N : ℚ) < A047259.P18246209752601493474.f1 j)) → Nat.count (fun j => (N : ℚ) < A047259.P18246209752601493474.f1 j) m = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro h
        have hm : ¬ ((N : ℚ) < A047259.P18246209752601493474.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
    have hcount : Nat.count (fun j => (N : ℚ) < A047259.P18246209752601493474.f1 j) M = 0 := hcount_zero M hpmin
    have hnth : Nat.nth (fun j => (N : ℚ) < A047259.P18246209752601493474.f1 j) 0 = M := by
      have h := Nat.nth_count (p := fun j => (N : ℚ) < A047259.P18246209752601493474.f1 j) hp
      rw [hcount] at h
      exact h
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hmodcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmodcases with hm | hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hp : ((3 * k : ℕ) : ℚ) < A047259.P18246209752601493474.f1 (6 * k + 1) := by
      rw [hf1_eq]
      have hndvd : ¬ 3 ∣ (6 * k + 1) := by
        intro hdvd
        obtain ⟨t, ht⟩ := hdvd
        omega
      rw [if_neg hndvd]
      push_cast
      linarith
    have hpmin : ∀ j, j < 6 * k + 1 → ¬ ((3 * k : ℕ) : ℚ) < A047259.P18246209752601493474.f1 j := by
      intro j hj hlt
      rw [hf1_eq] at hlt
      by_cases h3 : 3 ∣ j
      · rw [if_pos h3] at hlt
        have hjQ : (j : ℚ) ≤ 6 * (k : ℚ) := by
          have hjn : j ≤ 6 * k := by omega
          exact_mod_cast hjn
        push_cast at hlt
        linarith
      · rw [if_neg h3] at hlt
        have hjQ : (j : ℚ) ≤ 6 * (k : ℚ) := by
          have hjn : j ≤ 6 * k := by omega
          exact_mod_cast hjn
        push_cast at hlt
        linarith
    have ha : A047259.P18246209752601493474.a (3 * k) = 6 * k + 1 := by
      simp only [A047259.P18246209752601493474.a, SequenceMachineLib.memo_apply]
      exact nth_eq_of (3 * k) (6 * k + 1) hp hpmin
    have hA : A047259 (3 * k + 1) = (A047259.P9768234234403488961.a (3 * k) : ℤ) := by
      simp [A047259]
    rw [hA, ha, Hb0 k]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have hp : ((3 * k + 1 : ℕ) : ℚ) < A047259.P18246209752601493474.f1 (6 * k + 4) := by
      rw [hf1_eq]
      have hndvd : ¬ 3 ∣ (6 * k + 4) := by
        intro hdvd
        obtain ⟨t, ht⟩ := hdvd
        omega
      rw [if_neg hndvd]
      push_cast
      linarith
    have hpmin : ∀ j, j < 6 * k + 4 → ¬ ((3 * k + 1 : ℕ) : ℚ) < A047259.P18246209752601493474.f1 j := by
      intro j hj hlt
      rw [hf1_eq] at hlt
      by_cases h3 : 3 ∣ j
      · rw [if_pos h3] at hlt
        have hjQ : (j : ℚ) ≤ 6 * (k : ℚ) + 3 := by
          have hjn : j ≤ 6 * k + 3 := by omega
          exact_mod_cast hjn
        push_cast at hlt
        linarith
      · rw [if_neg h3] at hlt
        have hjQ : (j : ℚ) ≤ 6 * (k : ℚ) + 2 := by
          have hjn : j ≤ 6 * k + 2 := by omega
          exact_mod_cast hjn
        push_cast at hlt
        linarith
    have ha : A047259.P18246209752601493474.a (3 * k + 1) = 6 * k + 4 := by
      simp only [A047259.P18246209752601493474.a, SequenceMachineLib.memo_apply]
      exact nth_eq_of (3 * k + 1) (6 * k + 4) hp hpmin
    have hA : A047259 (3 * k + 1 + 1) = (A047259.P9768234234403488961.a (3 * k + 1) : ℤ) := by
      simp [A047259]
    rw [hA, ha, Hb1 k]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have hp : ((3 * k + 2 : ℕ) : ℚ) < A047259.P18246209752601493474.f1 (6 * k + 5) := by
      rw [hf1_eq]
      have hndvd : ¬ 3 ∣ (6 * k + 5) := by
        intro hdvd
        obtain ⟨t, ht⟩ := hdvd
        omega
      rw [if_neg hndvd]
      push_cast
      linarith
    have hpmin : ∀ j, j < 6 * k + 5 → ¬ ((3 * k + 2 : ℕ) : ℚ) < A047259.P18246209752601493474.f1 j := by
      intro j hj hlt
      rw [hf1_eq] at hlt
      by_cases h3 : 3 ∣ j
      · rw [if_pos h3] at hlt
        have hjQ : (j : ℚ) ≤ 6 * (k : ℚ) + 4 := by
          have hjn : j ≤ 6 * k + 4 := by omega
          exact_mod_cast hjn
        push_cast at hlt
        linarith
      · rw [if_neg h3] at hlt
        have hjQ : (j : ℚ) ≤ 6 * (k : ℚ) + 4 := by
          have hjn : j ≤ 6 * k + 4 := by omega
          exact_mod_cast hjn
        push_cast at hlt
        linarith
    have ha : A047259.P18246209752601493474.a (3 * k + 2) = 6 * k + 5 := by
      simp only [A047259.P18246209752601493474.a, SequenceMachineLib.memo_apply]
      exact nth_eq_of (3 * k + 2) (6 * k + 5) hp hpmin
    have hA : A047259 (3 * k + 2 + 1) = (A047259.P9768234234403488961.a (3 * k + 2) : ℤ) := by
      simp [A047259]
    rw [hA, ha, Hb2 k]
