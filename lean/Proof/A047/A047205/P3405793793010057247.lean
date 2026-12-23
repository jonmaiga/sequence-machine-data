import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val((n+1)²+1, 5)]` -/
theorem A047205.P3405793793010057247.correct : A047205.P3405793793010057247.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hvpos : ∀ l : ℕ, 0 < l → 5 ∣ l → 0 < SequenceMachineLib.valuation l 5 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hdvdmod : ∀ j : ℕ, (5 ∣ (j + 1) ^ 2 + 1) ↔ j % 5 = 1 ∨ j % 5 = 2 := by
    intro j
    have hmod : ((j + 1) ^ 2 + 1) % 5 = (((j + 1) % 5) ^ 2 + 1) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    have hcases : (j + 1) % 5 = 0 ∨ (j + 1) % 5 = 1 ∨ (j + 1) % 5 = 2 ∨ (j + 1) % 5 = 3 ∨ (j + 1) % 5 = 4 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, hmod]
    rcases hcases with h | h | h | h | h <;> rw [h] <;> norm_num <;> omega
  have hP : ∀ j : ℕ, (P3405793793010057247.f1 j = P3405793793010057247.f2 j) ↔ j % 5 ≠ 1 ∧ j % 5 ≠ 2 := by
    intro j
    have hf1 : P3405793793010057247.f1 j = 0 := by
      simp [P3405793793010057247.f1]
    have hf2 : P3405793793010057247.f2 j = SequenceMachineLib.valuation ((j + 1) ^ 2 + 1) 5 := by
      simp [P3405793793010057247.f2]
    rw [hf1, hf2]
    constructor
    · intro h
      have hval : SequenceMachineLib.valuation ((j + 1) ^ 2 + 1) 5 = 0 := h.symm
      have hnot : ¬ 5 ∣ (j + 1) ^ 2 + 1 := by
        intro hd
        have hpos := hvpos _ (by omega) hd
        omega
      constructor
      · intro hj
        exact hnot ((hdvdmod j).mpr (Or.inl hj))
      · intro hj
        exact hnot ((hdvdmod j).mpr (Or.inr hj))
    · intro h
      have hnot : ¬ 5 ∣ (j + 1) ^ 2 + 1 := by
        rw [hdvdmod j]
        omega
      rw [hv0 _ hnot]
  have hcountP : ∀ m : ℕ, Nat.count (fun j => P3405793793010057247.f1 j = P3405793793010057247.f2 j) m = 3 * (m / 5) + (if m % 5 = 0 then 0 else if m % 5 ≤ 3 then 1 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hg : m % 5 = 1 ∨ m % 5 = 2
      · have hnot : ¬ (P3405793793010057247.f1 m = P3405793793010057247.f2 m) := by
          intro hbad
          have hb := (hP m).mp hbad
          omega
        rw [if_neg hnot]
        split_ifs <;> omega
      · have hgood : P3405793793010057247.f1 m = P3405793793010057247.f2 m := (hP m).mpr (by omega)
        rw [if_pos hgood]
        split_ifs <;> omega
  have hnth : ∀ k : ℕ, Nat.nth (fun j => P3405793793010057247.f1 j = P3405793793010057247.f2 j) k = 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) := by
    intro k
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hgood : (5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4)) % 5 ≠ 1 ∧ (5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4)) % 5 ≠ 2 := by
      rcases hcases with hk | hk | hk
      · have heq : 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) = 5 * (k / 3) := by simp [hk]
        rw [heq]
        exact ⟨by omega, by omega⟩
      · have heq : 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) = 5 * (k / 3) + 3 := by simp [hk]
        rw [heq]
        exact ⟨by omega, by omega⟩
      · have heq : 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) = 5 * (k / 3) + 4 := by simp [hk]
        rw [heq]
        exact ⟨by omega, by omega⟩
    have hcountk : Nat.count (fun j => P3405793793010057247.f1 j = P3405793793010057247.f2 j) (5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4)) = k := by
      rw [hcountP]
      rcases hcases with hk | hk | hk
      · have heq : 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) = 5 * (k / 3) := by simp [hk]
        have hdiv : (5 * (k / 3)) / 5 = k / 3 := by omega
        have hmod : (5 * (k / 3)) % 5 = 0 := by omega
        rw [heq, hdiv, hmod]
        simp
        omega
      · have heq : 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) = 5 * (k / 3) + 3 := by simp [hk]
        have hdiv : (5 * (k / 3) + 3) / 5 = k / 3 := by omega
        have hmod : (5 * (k / 3) + 3) % 5 = 3 := by omega
        rw [heq, hdiv, hmod]
        simp
        omega
      · have heq : 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) = 5 * (k / 3) + 4 := by simp [hk]
        have hdiv : (5 * (k / 3) + 4) / 5 = k / 3 := by omega
        have hmod : (5 * (k / 3) + 4) % 5 = 4 := by omega
        rw [heq, hdiv, hmod]
        simp
        omega
    have h1 : Nat.nth (fun j => P3405793793010057247.f1 j = P3405793793010057247.f2 j) (Nat.count (fun j => P3405793793010057247.f1 j = P3405793793010057247.f2 j) (5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4))) = 5 * (k / 3) + (if k % 3 = 0 then 0 else if k % 3 = 1 then 3 else 4) := by
      apply Nat.nth_count
      exact (hP _).mpr hgood
    rw [hcountk] at h1
    exact h1
  have hb0 : A047205.P15681585372041631801.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hb1 : A047205.P15681585372041631801.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hb2 : A047205.P15681585372041631801.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hb3 : A047205.P15681585372041631801.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hrec : ∀ m : ℕ, 4 ≤ m → A047205.P15681585372041631801.a m = A047205.P15681585372041631801.a (m - 1) + A047205.P15681585372041631801.a (m - 3) - A047205.P15681585372041631801.a (m - 4) := by
    intro m hm
    have hlen : ([0, 3, 4, 5] : List ℤ).length ≤ m := by simpa using hm
    simp only [A047205.P15681585372041631801.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only []
    rw [if_pos (by omega : m - 1 < m), if_pos (by omega : m - 3 < m), if_pos (by omega : m - 4 < m)]
  have hbcand : ∀ m : ℕ, A047205.P15681585372041631801.a m = ((5 * (m / 3) + (if m % 3 = 0 then 0 else if m % 3 = 1 then 3 else 4) : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hlt : m < 4
    · interval_cases m <;> simp [hb0, hb1, hb2, hb3]
    · have hm4 : 4 ≤ m := by omega
      rw [hrec m hm4, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
      have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hcases with hm | hm | hm
      · have e1 : (m - 1) % 3 = 2 := by omega
        have e3 : (m - 3) % 3 = 0 := by omega
        have e4 : (m - 4) % 3 = 2 := by omega
        simp [hm, e1, e3, e4]
        push_cast
        omega
      · have e1 : (m - 1) % 3 = 0 := by omega
        have e3 : (m - 3) % 3 = 1 := by omega
        have e4 : (m - 4) % 3 = 0 := by omega
        simp [hm, e1, e3, e4]
        push_cast
        omega
      · have e1 : (m - 1) % 3 = 1 := by omega
        have e3 : (m - 3) % 3 = 2 := by omega
        have e4 : (m - 4) % 3 = 1 := by omega
        simp [hm, e1, e3, e4]
        push_cast
        omega
  have ha : P3405793793010057247.a n = Nat.nth (fun j => P3405793793010057247.f1 j = P3405793793010057247.f2 j) n := by
    simp [P3405793793010057247.a, SequenceMachineLib.nth_eq]
  simp only [A047205, Nat.add_sub_cancel]
  rw [ha, hnth n, hbcand n]
