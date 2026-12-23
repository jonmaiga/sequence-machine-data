import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n+4, 6)]` -/
theorem A047252.P2056956911463235287.correct : A047252.P2056956911463235287.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 6 ∣ l → SequenceMachineLib.valuation l 6 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 6 ∣ l → 0 < SequenceMachineLib.valuation l 6 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hP : ∀ j : ℕ, (P2056956911463235287.f1 j = P2056956911463235287.f2 j) ↔ j % 6 ≠ 2 := by
    intro j
    have hf1 : P2056956911463235287.f1 j = 0 := by
      simp [P2056956911463235287.f1]
    have hf2 : P2056956911463235287.f2 j = SequenceMachineLib.valuation (j + 4) 6 := by
      simp [P2056956911463235287.f2]
    rw [hf1, hf2]
    constructor
    · intro h hbad
      have hvzero : SequenceMachineLib.valuation (j + 4) 6 = 0 := by omega
      have hdvd : 6 ∣ j + 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have hvpos : 0 < SequenceMachineLib.valuation (j + 4) 6 := hv_pos (j + 4) (by omega) hdvd
      omega
    · intro hgood
      have hnotdvd : ¬ 6 ∣ j + 4 := by
        intro hd
        have hm : (j + 4) % 6 = 0 := by omega
        omega
      have hv : SequenceMachineLib.valuation (j + 4) 6 = 0 := hv0 (j + 4) hnotdvd
      rw [hv]
  have hcountP : ∀ m : ℕ, Nat.count (fun j => P2056956911463235287.f1 j = P2056956911463235287.f2 j) m = m - (m + 3) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 6 ≠ 2 := (hP m).mp hif
        omega
      · have hmbad : m % 6 = 2 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 3) / 5) % 6 ≠ 2 := by omega
  have hcount_n : Nat.count (fun j => P2056956911463235287.f1 j = P2056956911463235287.f2 j) (n + (n + 3) / 5) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P2056956911463235287.f1 j = P2056956911463235287.f2 j) n = n + (n + 3) / 5 := by
    have hnth_count : Nat.nth (fun j => P2056956911463235287.f1 j = P2056956911463235287.f2 j) (Nat.count (fun j => P2056956911463235287.f1 j = P2056956911463235287.f2 j) (n + (n + 3) / 5)) = n + (n + 3) / 5 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hrec : ∀ k : ℕ, A047252.P1494296195459283499.a k = ((k + (k + 3) / 5 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 6
    · interval_cases k <;> norm_num [A047252.P1494296195459283499.a, SequenceMachineLib.rec_of_lt]
    · have hk6 : 6 ≤ k := by omega
      have h1 : k - 1 < k := by omega
      have h5 : k - 5 < k := by omega
      have h6 : k - 6 < k := by omega
      have hstep : A047252.P1494296195459283499.a k =
          A047252.P1494296195459283499.a (k - 1) + A047252.P1494296195459283499.a (k - 5) - A047252.P1494296195459283499.a (k - 6) := by
        have h := @SequenceMachineLib.rec_of_le ℤ _ [(0 : ℤ), 1, 3, 4, 5, 6] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) k (by simp; omega)
        simp only [A047252.P1494296195459283499.a]
        rw [h]
        simp [h1, h5, h6]
      rw [hstep, ih (k - 1) h1, ih (k - 5) h5, ih (k - 6) h6]
      omega
  have ha : P2056956911463235287.a n = Nat.nth (fun j => P2056956911463235287.f1 j = P2056956911463235287.f2 j) n := by
    simp only [P2056956911463235287.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hA : A047252 (n + 1) = A047252.P1494296195459283499.a n := by
    simp only [A047252, Nat.add_sub_cancel]
  rw [ha, hnthP, hA, hrec n]
