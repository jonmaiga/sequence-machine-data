import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[(n%3)²]+1]` -/
theorem A047205.P11063770808352344753.correct : A047205.P11063770808352344753.Spec := by
  classical
  have hf2_triple : ∀ k : ℕ, P11063770808352344753.f2 (3 * k) = 0 ∧ P11063770808352344753.f2 (3 * k + 1) = 1 ∧ P11063770808352344753.f2 (3 * k + 2) = 4 := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · have h : (3 * k) % 3 = 0 := by omega
      simp [P11063770808352344753.f2, h]
    · have h : (3 * k + 1) % 3 = 1 := by omega
      simp [P11063770808352344753.f2, h]
    · have h : (3 * k + 2) % 3 = 2 := by omega
      simp [P11063770808352344753.f2, h]
  have hf1_succ : ∀ n : ℕ, P11063770808352344753.f1 (n + 1) = P11063770808352344753.f1 n + P11063770808352344753.f2 (n + 1) := by
    intro n
    simp only [P11063770808352344753.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have hf1_triple : ∀ k : ℕ, P11063770808352344753.f1 (3 * k) = 5 * k + 1 ∧ P11063770808352344753.f1 (3 * k + 1) = 5 * k + 2 ∧ P11063770808352344753.f1 (3 * k + 2) = 5 * k + 6 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_⟩ <;> simp [P11063770808352344753.f1, P11063770808352344753.f2, Finset.sum_range_succ]
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2⟩ := ih
        have ha : P11063770808352344753.f1 (3 * (k + 1)) = 5 * (k + 1) + 1 := by
          have harg : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
          rw [harg, hf1_succ (3 * k + 2), ih2]
          have hf : P11063770808352344753.f2 ((3 * k + 2) + 1) = 0 := by
            have e : (3 * k + 2) + 1 = 3 * (k + 1) := by ring
            rw [e]
            exact (hf2_triple (k + 1)).1
          rw [hf]
          ring
        have hb : P11063770808352344753.f1 (3 * (k + 1) + 1) = 5 * (k + 1) + 2 := by
          rw [hf1_succ (3 * (k + 1)), ha, (hf2_triple (k + 1)).2.1]
        have hc : P11063770808352344753.f1 (3 * (k + 1) + 2) = 5 * (k + 1) + 6 := by
          rw [hf1_succ (3 * (k + 1) + 1), hb, (hf2_triple (k + 1)).2.2]
        exact ⟨ha, hb, hc⟩
  have hf1_mod : ∀ j : ℕ, P11063770808352344753.f1 j % 5 = 1 ∨ P11063770808352344753.f1 j % 5 = 2 := by
    intro j
    have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have h := (hf1_triple (j / 3)).1
      have ej : 3 * (j / 3) = j := by omega
      rw [ej] at h
      rw [h]
      left
      omega
    · have h := (hf1_triple (j / 3)).2.1
      have ej : 3 * (j / 3) + 1 = j := by omega
      rw [ej] at h
      rw [h]
      right
      omega
    · have h := (hf1_triple (j / 3)).2.2
      have ej : 3 * (j / 3) + 2 = j := by omega
      rw [ej] at h
      rw [h]
      left
      omega
  have hpred : ∀ x : ℕ, (∀ j : ℕ, P11063770808352344753.f1 j ≠ x) ↔ (x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) := by
    intro x
    constructor
    · intro h
      have hr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
      rcases hr with h0 | h1 | h2 | h3 | h4
      · left
        exact h0
      · exfalso
        have hex : P11063770808352344753.f1 (3 * (x / 5)) = x := by
          rw [(hf1_triple (x / 5)).1]
          omega
        exact h _ hex
      · exfalso
        have hex : P11063770808352344753.f1 (3 * (x / 5) + 1) = x := by
          rw [(hf1_triple (x / 5)).2.1]
          omega
        exact h _ hex
      · right
        left
        exact h3
      · right
        right
        exact h4
    · intro h j hj
      have hmod := hf1_mod j
      rw [hj] at hmod
      rcases h with h0 | h3 | h4 <;> rcases hmod with hm | hm <;> omega
  have hp_eq : (fun x : ℕ => ∀ j : ℕ, P11063770808352344753.f1 j ≠ x) = (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) := by
    funext x
    apply propext
    exact hpred x
  have hq_true : ∀ m : ℕ, m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4 → Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (m + 1) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) m + 1 := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hq_false : ∀ m : ℕ, ¬ (m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4) → Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (m + 1) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) m := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount_triple : ∀ k : ℕ, Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k) = 3 * k ∧ Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 3) = 3 * k + 1 ∧ Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 4) = 3 * k + 2 := by
    intro k
    induction k with
    | zero =>
        have hz : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) 0 = 0 := by simp
        have e1 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) 1 = 1 := by
          have h := hq_true 0 (by norm_num)
          simpa [hz] using h
        have e2 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) 2 = 1 := by
          have h := hq_false 1 (by norm_num)
          simpa [e1] using h
        have e3 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) 3 = 1 := by
          have h := hq_false 2 (by norm_num)
          simpa [e2] using h
        have e4 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) 4 = 2 := by
          have h := hq_true 3 (by norm_num)
          simpa [e3] using h
        refine ⟨by simpa using hz, by simpa using e3, by simpa using e4⟩
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2⟩ := ih
        have hm0 : (5 * k) % 5 = 0 := by omega
        have hm1 : (5 * k + 1) % 5 = 1 := by omega
        have hm2 : (5 * k + 2) % 5 = 2 := by omega
        have hm3 : (5 * k + 3) % 5 = 3 := by omega
        have hm4 : (5 * k + 4) % 5 = 4 := by omega
        have hm5 : (5 * k + 5) % 5 = 0 := by omega
        have hm6 : (5 * k + 6) % 5 = 1 := by omega
        have hm7 : (5 * k + 7) % 5 = 2 := by omega
        have hm8 : (5 * k + 8) % 5 = 3 := by omega
        have c1 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 1) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k) + 1 := hq_true (5 * k) (by simp [hm0])
        have c2 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 2) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 1) := hq_false (5 * k + 1) (by simp [hm1])
        have c3 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 3) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 2) := hq_false (5 * k + 2) (by simp [hm2])
        have c4 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 4) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 3) + 1 := hq_true (5 * k + 3) (by simp [hm3])
        have c5 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 5) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 4) + 1 := hq_true (5 * k + 4) (by simp [hm4])
        have c6 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 6) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 5) + 1 := hq_true (5 * k + 5) (by simp [hm5])
        have c7 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 7) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 6) := hq_false (5 * k + 6) (by simp [hm6])
        have c8 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 8) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 7) := hq_false (5 * k + 7) (by simp [hm7])
        have c9 : Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 9) = Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 8) + 1 := hq_true (5 * k + 8) (by simp [hm8])
        refine ⟨?_, ?_, ?_⟩
        · have e : 5 * (k + 1) = 5 * k + 5 := by ring
          rw [e]
          omega
        · have e : 5 * (k + 1) + 3 = 5 * k + 8 := by ring
          rw [e]
          omega
        · have e : 5 * (k + 1) + 4 = 5 * k + 9 := by ring
          rw [e]
          omega
  have hnth_triple : ∀ k : ℕ, Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (3 * k) = 5 * k ∧ Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (3 * k + 1) = 5 * k + 3 ∧ Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (3 * k + 2) = 5 * k + 4 := by
    intro k
    obtain ⟨hc0, hc1, hc2⟩ := hcount_triple k
    refine ⟨?_, ?_, ?_⟩
    · have hm : (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k) := by
        have h : (5 * k) % 5 = 0 := by omega
        simp [h]
      have h : Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k)) = 5 * k := Nat.nth_count hm
      rw [hc0] at h
      exact h
    · have hm : (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 3) := by
        have h : (5 * k + 3) % 5 = 3 := by omega
        simp [h]
      have h : Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 3)) = 5 * k + 3 := Nat.nth_count hm
      rw [hc1] at h
      exact h
    · have hm : (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 4) := by
        have h : (5 * k + 4) % 5 = 4 := by omega
        simp [h]
      have h : Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) (5 * k + 4)) = 5 * k + 4 := Nat.nth_count hm
      rw [hc2] at h
      exact h
  have hnthE : ∀ n : ℕ, Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) n = 5 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 3 else 4) := by
    intro n
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have en : n = 3 * (n / 3) := by omega
      have hn_eq : Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) n = 5 * (n / 3) := by
        nth_rewrite 1 [en]
        exact (hnth_triple (n / 3)).1
      rw [hn_eq]
      simp [hr]
    · have en : n = 3 * (n / 3) + 1 := by omega
      have hn_eq : Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) n = 5 * (n / 3) + 3 := by
        nth_rewrite 1 [en]
        exact (hnth_triple (n / 3)).2.1
      rw [hn_eq]
      simp [hr]
    · have en : n = 3 * (n / 3) + 2 := by omega
      have hn_eq : Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 3 ∨ x % 5 = 4) n = 5 * (n / 3) + 4 := by
        nth_rewrite 1 [en]
        exact (hnth_triple (n / 3)).2.2
      rw [hn_eq]
      simp [hr]
  have hE_rec : ∀ n : ℕ, 4 ≤ n → ((5 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 3 else 4) : ℕ) : ℤ) = ((5 * ((n - 1) / 3) + (if (n - 1) % 3 = 0 then 0 else if (n - 1) % 3 = 1 then 3 else 4) : ℕ) : ℤ) + ((5 * ((n - 3) / 3) + (if (n - 3) % 3 = 0 then 0 else if (n - 3) % 3 = 1 then 3 else 4) : ℕ) : ℤ) - ((5 * ((n - 4) / 3) + (if (n - 4) % 3 = 0 then 0 else if (n - 4) % 3 = 1 then 3 else 4) : ℕ) : ℤ) := by
    intro n hn
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have hk : 2 ≤ n / 3 := by omega
      have e_n : 5 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 3 else 4) = 5 * (n / 3) := by simp [hr]
      have e1 : 5 * ((n - 1) / 3) + (if (n - 1) % 3 = 0 then 0 else if (n - 1) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 1) + 4 := by
        have hd : (n - 1) / 3 = n / 3 - 1 := by omega
        have hm : (n - 1) % 3 = 2 := by omega
        simp [hd, hm]
      have e3 : 5 * ((n - 3) / 3) + (if (n - 3) % 3 = 0 then 0 else if (n - 3) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 1) := by
        have hd : (n - 3) / 3 = n / 3 - 1 := by omega
        have hm : (n - 3) % 3 = 0 := by omega
        simp [hd, hm]
      have e4 : 5 * ((n - 4) / 3) + (if (n - 4) % 3 = 0 then 0 else if (n - 4) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 2) + 4 := by
        have hd : (n - 4) / 3 = n / 3 - 2 := by omega
        have hm : (n - 4) % 3 = 2 := by omega
        simp [hd, hm]
      rw [e_n, e1, e3, e4]
      omega
    · have hk : 1 ≤ n / 3 := by omega
      have e_n : 5 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 3 else 4) = 5 * (n / 3) + 3 := by simp [hr]
      have e1 : 5 * ((n - 1) / 3) + (if (n - 1) % 3 = 0 then 0 else if (n - 1) % 3 = 1 then 3 else 4) = 5 * (n / 3) := by
        have hd : (n - 1) / 3 = n / 3 := by omega
        have hm : (n - 1) % 3 = 0 := by omega
        simp [hd, hm]
      have e3 : 5 * ((n - 3) / 3) + (if (n - 3) % 3 = 0 then 0 else if (n - 3) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 1) + 3 := by
        have hd : (n - 3) / 3 = n / 3 - 1 := by omega
        have hm : (n - 3) % 3 = 1 := by omega
        simp [hd, hm]
      have e4 : 5 * ((n - 4) / 3) + (if (n - 4) % 3 = 0 then 0 else if (n - 4) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 1) := by
        have hd : (n - 4) / 3 = n / 3 - 1 := by omega
        have hm : (n - 4) % 3 = 0 := by omega
        simp [hd, hm]
      rw [e_n, e1, e3, e4]
      omega
    · have hk : 1 ≤ n / 3 := by omega
      have e_n : 5 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 3 else 4) = 5 * (n / 3) + 4 := by simp [hr]
      have e1 : 5 * ((n - 1) / 3) + (if (n - 1) % 3 = 0 then 0 else if (n - 1) % 3 = 1 then 3 else 4) = 5 * (n / 3) + 3 := by
        have hd : (n - 1) / 3 = n / 3 := by omega
        have hm : (n - 1) % 3 = 1 := by omega
        simp [hd, hm]
      have e3 : 5 * ((n - 3) / 3) + (if (n - 3) % 3 = 0 then 0 else if (n - 3) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 1) + 4 := by
        have hd : (n - 3) / 3 = n / 3 - 1 := by omega
        have hm : (n - 3) % 3 = 2 := by omega
        simp [hd, hm]
      have e4 : 5 * ((n - 4) / 3) + (if (n - 4) % 3 = 0 then 0 else if (n - 4) % 3 = 1 then 3 else 4) = 5 * (n / 3 - 1) + 3 := by
        have hd : (n - 4) / 3 = n / 3 - 1 := by omega
        have hm : (n - 4) % 3 = 1 := by omega
        simp [hd, hm]
      rw [e_n, e1, e3, e4]
      omega
  have hB0 : P15681585372041631801.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hB1 : P15681585372041631801.a 1 = 3 := by
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hB2 : P15681585372041631801.a 2 = 4 := by
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hB3 : P15681585372041631801.a 3 = 5 := by
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hB_rec : ∀ n : ℕ, 4 ≤ n → P15681585372041631801.a n = P15681585372041631801.a (n - 1) + P15681585372041631801.a (n - 3) - P15681585372041631801.a (n - 4) := by
    intro n hn
    have hlen : ([0, 3, 4, 5] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    dsimp only at h
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)] at h
    exact h
  have hB : ∀ n : ℕ, P15681585372041631801.a n = ((5 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 3 else 4) : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 4
    · interval_cases n <;> simp only [hB0, hB1, hB2, hB3] <;> norm_num
    · have hn4 : 4 ≤ n := by omega
      rw [hB_rec n hn4, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
      exact (hE_rec n hn4).symm
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q], p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  intro n
  have hA : A047205 (n + 1) = P15681585372041631801.a n := rfl
  rw [hA]
  simp only [P11063770808352344753.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [nth_congr hp_eq n, hnthE n, hB n]
