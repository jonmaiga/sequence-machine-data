import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-a(a(n-2))]` with `a(0)=0, a(1)=2, a(2)=1` -/
theorem A047244.P17944048989336633897.correct : A047244.P17944048989336633897.Spec := by
  intro n
  have hf0 : A047244.P17944048989336633897.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 2)).toNat) 0 (by decide)
    simpa [A047244.P17944048989336633897.f1] using h
  have hf1 : A047244.P17944048989336633897.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 2)).toNat) 1 (by decide)
    simpa [A047244.P17944048989336633897.f1] using h
  have hf2 : A047244.P17944048989336633897.f1 2 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 2)).toNat) 2 (by decide)
    simpa [A047244.P17944048989336633897.f1] using h
  have hf : ∀ k : ℕ, A047244.P17944048989336633897.f1 k =
      if k = 0 then (0 : ℤ) else if k % 3 = 1 then 2 else if k % 3 = 2 then 1 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk3 : k < 3
      · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hkcases with rfl | rfl | rfl
        · simp [hf0]
        · simp [hf1]
        · simp [hf2]
      · have hk : 3 ≤ k := by omega
        have hle := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 1] : List ℤ)
          (fun n f1 => 4 - f1 (f1 (n - 2)).toNat) k (by simpa using hk)
        have hstep : A047244.P17944048989336633897.f1 k =
            4 - (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0)
              (((fun i => if i < k then A047244.P17944048989336633897.f1 i else 0) (k - 2)).toNat) := hle
        have hkmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkmod with hmod | hmod | hmod
        · have hv : A047244.P17944048989336633897.f1 (k - 2) = 2 := by
            rw [ih (k - 2) (by omega)]
            have hne : k - 2 ≠ 0 := by omega
            have hm : (k - 2) % 3 = 1 := by omega
            simp [hne, hm]
          have hm_eq : (A047244.P17944048989336633897.f1 (k - 2)).toNat = 2 := by
            rw [hv]; norm_num
          have hm_lt : (A047244.P17944048989336633897.f1 (k - 2)).toNat < k := by
            rw [hm_eq]; omega
          have hg1 : (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0) (k - 2) =
              A047244.P17944048989336633897.f1 (k - 2) := by
            simp [show k - 2 < k by omega]
          have hg2 : (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0)
              ((A047244.P17944048989336633897.f1 (k - 2)).toNat) =
              A047244.P17944048989336633897.f1 ((A047244.P17944048989336633897.f1 (k - 2)).toNat) := by
            simp [hm_lt]
          have hkne : k ≠ 0 := by omega
          rw [hstep, hg1, hg2, hm_eq, hf2]
          norm_num [hkne, hmod]
        · have hv : A047244.P17944048989336633897.f1 (k - 2) = 1 := by
            rw [ih (k - 2) (by omega)]
            have hne : k - 2 ≠ 0 := by omega
            have hm : (k - 2) % 3 = 2 := by omega
            simp [hne, hm]
          have hm_eq : (A047244.P17944048989336633897.f1 (k - 2)).toNat = 1 := by
            rw [hv]; norm_num
          have hm_lt : (A047244.P17944048989336633897.f1 (k - 2)).toNat < k := by
            rw [hm_eq]; omega
          have hg1 : (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0) (k - 2) =
              A047244.P17944048989336633897.f1 (k - 2) := by
            simp [show k - 2 < k by omega]
          have hg2 : (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0)
              ((A047244.P17944048989336633897.f1 (k - 2)).toNat) =
              A047244.P17944048989336633897.f1 ((A047244.P17944048989336633897.f1 (k - 2)).toNat) := by
            simp [hm_lt]
          have hkne : k ≠ 0 := by omega
          rw [hstep, hg1, hg2, hm_eq, hf1]
          norm_num [hkne, hmod]
        · have hv : A047244.P17944048989336633897.f1 (k - 2) = 3 := by
            rw [ih (k - 2) (by omega)]
            have hne : k - 2 ≠ 0 := by omega
            have hm : (k - 2) % 3 = 0 := by omega
            simp [hne, hm]
          have hm_eq : (A047244.P17944048989336633897.f1 (k - 2)).toNat = 3 := by
            rw [hv]; norm_num
          have hm_lt : (A047244.P17944048989336633897.f1 (k - 2)).toNat < k := by
            rw [hm_eq]; omega
          have hg1 : (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0) (k - 2) =
              A047244.P17944048989336633897.f1 (k - 2) := by
            simp [show k - 2 < k by omega]
          have hg2 : (fun i => if i < k then A047244.P17944048989336633897.f1 i else 0)
              ((A047244.P17944048989336633897.f1 (k - 2)).toNat) =
              A047244.P17944048989336633897.f1 ((A047244.P17944048989336633897.f1 (k - 2)).toNat) := by
            simp [hm_lt]
          have hf3val : A047244.P17944048989336633897.f1 3 = 3 := by
            have h := ih 3 (by omega)
            simpa using h
          have hkne : k ≠ 0 := by omega
          rw [hstep, hg1, hg2, hm_eq, hf3val]
          norm_num [hkne, hmod]
  have hB0 : A047244.P6841592920032044211.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have hB1 : A047244.P6841592920032044211.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have hB2 : A047244.P6841592920032044211.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have hB3 : A047244.P6841592920032044211.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have hrecB : ∀ k : ℕ, 4 ≤ k → A047244.P6841592920032044211.a k =
      A047244.P6841592920032044211.a (k - 1) +
        A047244.P6841592920032044211.a (k - 3) -
        A047244.P6841592920032044211.a (k - 4) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047244.P6841592920032044211.a, h1, h3, h4] using h
  have hBform : ∀ k : ℕ, A047244.P6841592920032044211.a k =
      6 * ((k / 3 : ℕ) : ℤ) + (if k % 3 = 1 then (2 : ℤ) else if k % 3 = 2 then 3 else 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hkcases with rfl | rfl | rfl | rfl
        · norm_num [hB0]
        · norm_num [hB1]
        · norm_num [hB2]
        · norm_num [hB3]
      · have hk : 4 ≤ k := by omega
        have hkmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkmod with hmod | hmod | hmod
        · rw [hrecB k hk, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
          have e1 : (k - 1) % 3 = 2 := by omega
          have e3 : (k - 3) % 3 = 0 := by omega
          have e4 : (k - 4) % 3 = 2 := by omega
          simp [hmod, e1, e3, e4] <;> omega
        · rw [hrecB k hk, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
          have e1 : (k - 1) % 3 = 0 := by omega
          have e3 : (k - 3) % 3 = 1 := by omega
          have e4 : (k - 4) % 3 = 0 := by omega
          simp [hmod, e1, e3, e4] <;> omega
        · rw [hrecB k hk, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
          have e1 : (k - 1) % 3 = 1 := by omega
          have e3 : (k - 3) % 3 = 2 := by omega
          have e4 : (k - 4) % 3 = 1 := by omega
          simp [hmod, e1, e3, e4] <;> omega
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1),
      A047244.P17944048989336633897.f1 j) =
      6 * ((m / 3 : ℕ) : ℤ) + (if m % 3 = 1 then (2 : ℤ) else if m % 3 = 2 then 3 else 0) := by
    intro m
    induction m with
    | zero =>
      simp [Finset.sum_range_succ, hf0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hf (m + 1)]
      have hkmod : (m + 1) % 3 = 0 ∨ (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2 := by omega
      have hne : m + 1 ≠ 0 := by omega
      rcases hkmod with hmod | hmod | hmod
      · have hm : m % 3 = 2 := by omega
        simp [Nat.succ_eq_add_one, hmod, hm, hne] <;> omega
      · have hm : m % 3 = 0 := by omega
        simp [Nat.succ_eq_add_one, hmod, hm, hne] <;> omega
      · have hm : m % 3 = 1 := by omega
        simp [Nat.succ_eq_add_one, hmod, hm, hne] <;> omega
  have ha_eq : A047244.P17944048989336633897.a n =
      ∑ j ∈ Finset.range (n + 1), A047244.P17944048989336633897.f1 j := by
    simp only [A047244.P17944048989336633897.a, SequenceMachineLib.memo_apply]
  rw [ha_eq, hsum n]
  have hRHS : A047244 (n + 1) = A047244.P6841592920032044211.a n := by
    simp [A047244]
  rw [hRHS, hBform n]
