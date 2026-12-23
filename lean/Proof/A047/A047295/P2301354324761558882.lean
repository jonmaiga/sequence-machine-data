import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047294(n+1), A008589(n)]` -/
theorem A047295.P2301354324761558882.correct : A047295.P2301354324761558882.Spec := by
  intro n
  classical
  set F := fun m : ℕ => 7 * (m / 5) + (if m % 5 = 0 then 0 else if m % 5 = 1 then 1 else if m % 5 = 2 then 2 else if m % 5 = 3 then 4 else 6) with hFdef
  have hF : ∀ m, F m = 7 * (m / 5) + (if m % 5 = 0 then 0 else if m % 5 = 1 then 1 else if m % 5 = 2 then 2 else if m % 5 = 3 then 4 else 6) := fun m => rfl
  have hBsmall : ∀ k, k < 5 → A047294.P7003508793639367296.a k = 7 * ((k / 4 : ℕ) : ℤ) + (if k % 4 = 0 then 1 else if k % 4 = 1 then 2 else if k % 4 = 2 then 4 else 6) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show k < ([1, 2, 4, 6, 8] : List ℤ).length by simpa using hk)
    simp only [A047294.P7003508793639367296.a, SequenceMachineLib.memo_apply]
    rw [h]
    interval_cases k <;> first | rfl | norm_num | decide +revert
  have hB : ∀ k, A047294.P7003508793639367296.a k = 7 * ((k / 4 : ℕ) : ℤ) + (if k % 4 = 0 then 1 else if k % 4 = 1 then 2 else if k % 4 = 2 then 4 else 6) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 5
    · exact hBsmall k hk
    · have hrec : A047294.P7003508793639367296.a k = A047294.P7003508793639367296.a (k - 1) + A047294.P7003508793639367296.a (k - 4) - A047294.P7003508793639367296.a (k - 5) := by
        have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simpa using (show 5 ≤ k by omega))
        simp only [A047294.P7003508793639367296.a, SequenceMachineLib.memo_apply]
        rw [h]
        simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
      rw [hrec, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk4 with h | h | h | h
      · have e1 : (k - 1) % 4 = 3 := by omega
        have e4 : (k - 4) % 4 = 0 := by omega
        have e5 : (k - 5) % 4 = 3 := by omega
        simp [h, e1, e4, e5] <;> omega
      · have e1 : (k - 1) % 4 = 0 := by omega
        have e4 : (k - 4) % 4 = 1 := by omega
        have e5 : (k - 5) % 4 = 0 := by omega
        simp [h, e1, e4, e5] <;> omega
      · have e1 : (k - 1) % 4 = 1 := by omega
        have e4 : (k - 4) % 4 = 2 := by omega
        have e5 : (k - 5) % 4 = 1 := by omega
        simp [h, e1, e4, e5] <;> omega
      · have e1 : (k - 1) % 4 = 2 := by omega
        have e4 : (k - 4) % 4 = 3 := by omega
        have e5 : (k - 5) % 4 = 2 := by omega
        simp [h, e1, e4, e5] <;> omega
  have hf1 : ∀ j, A047295.P2301354324761558882.f1 j = A047294.P7003508793639367296.a j := by
    intro j
    simp only [A047295.P2301354324761558882.f1, SequenceMachineLib.memo_apply, A047294, Nat.add_sub_cancel]
  have hf2 : ∀ j, A047295.P2301354324761558882.f2 j = 7 * (j : ℤ) := by
    intro j
    simp only [A047295.P2301354324761558882.f2, SequenceMachineLib.memo_apply, A008589, A008589.P8963889148823201939.a, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ, ((∃ j, A047295.P2301354324761558882.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (x : ℤ)) ↔ x % 7 ≠ 3 ∧ x % 7 ≠ 5 := by
    intro x
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1 j, hB j] at hj
        have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hj4 with h | h | h | h <;> simp [h] at hj <;> omega
      · rw [hf2 j] at hj
        omega
    · rintro ⟨h3, h5⟩
      have hx7 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 6 := by omega
      rcases hx7 with h | h | h | h | h
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        omega
      · left
        refine ⟨4 * (x / 7), ?_⟩
        rw [hf1, hB]
        have hd : (4 * (x / 7)) / 4 = x / 7 := by omega
        have hm : (4 * (x / 7)) % 4 = 0 := by omega
        simp [hd, hm] <;> omega
      · left
        refine ⟨4 * (x / 7) + 1, ?_⟩
        rw [hf1, hB]
        have hd : (4 * (x / 7) + 1) / 4 = x / 7 := by omega
        have hm : (4 * (x / 7) + 1) % 4 = 1 := by omega
        simp [hd, hm] <;> omega
      · left
        refine ⟨4 * (x / 7) + 2, ?_⟩
        rw [hf1, hB]
        have hd : (4 * (x / 7) + 2) / 4 = x / 7 := by omega
        have hm : (4 * (x / 7) + 2) % 4 = 2 := by omega
        simp [hd, hm] <;> omega
      · left
        refine ⟨4 * (x / 7) + 3, ?_⟩
        rw [hf1, hB]
        have hd : (4 * (x / 7) + 3) / 4 = x / 7 := by omega
        have hm : (4 * (x / 7) + 3) % 4 = 3 := by omega
        simp [hd, hm] <;> omega
  have hcount : ∀ y : ℕ, Nat.count (fun x : ℕ => (∃ j, A047295.P2301354324761558882.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (x : ℤ)) y = y - (y + 3) / 7 - (y + 1) / 7 := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
        rw [Nat.count_succ, ih]
        by_cases h3 : y % 7 = 3
        · have hnot : ¬ ((∃ j, A047295.P2301354324761558882.f1 j = (y : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (y : ℤ)) := by
            intro hh
            exact ((hp_iff y).mp hh).1 h3
          rw [if_neg hnot]
          clear hnot
          omega
        · by_cases h5 : y % 7 = 5
          · have hnot : ¬ ((∃ j, A047295.P2301354324761558882.f1 j = (y : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (y : ℤ)) := by
              intro hh
              exact ((hp_iff y).mp hh).2 h5
            rw [if_neg hnot]
            clear hnot
            omega
          · have hyes : (∃ j, A047295.P2301354324761558882.f1 j = (y : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (y : ℤ) := (hp_iff y).mpr ⟨h3, h5⟩
            rw [if_pos hyes]
            clear hyes
            omega
  have hnth : ∀ m, Nat.nth (fun x : ℕ => (∃ j, A047295.P2301354324761558882.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (x : ℤ)) m = F m := by
    intro m
    have hm5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    have hFmod : F m % 7 ≠ 3 ∧ F m % 7 ≠ 5 := by
      rcases hm5 with h | h | h | h | h <;> simp [hF, h] <;> omega
    have hpF : (∃ j, A047295.P2301354324761558882.f1 j = ((F m : ℕ) : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = ((F m : ℕ) : ℤ) := (hp_iff (F m)).mpr hFmod
    have hcnt : Nat.count (fun x : ℕ => (∃ j, A047295.P2301354324761558882.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (x : ℤ)) (F m) = m := by
      clear hpF
      rw [hcount, hF]
      rcases hm5 with h | h | h | h | h <;> simp [h] <;> omega
    have h := Nat.nth_count (p := fun x : ℕ => (∃ j, A047295.P2301354324761558882.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P2301354324761558882.f2 j = (x : ℤ)) hpF
    rw [hcnt] at h
    exact h
  have hogf0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hogf1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hogf0]
    decide
  have hogf2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hogf0, hogf1]
    decide
  have hogf3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hogf0, hogf1, hogf2]
    decide
  have hogf4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hogf0, hogf1, hogf2, hogf3]
    decide
  have hogf5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hogf0, hogf1, hogf2, hogf3, hogf4]
    decide
  have hCsmall : ∀ m, m < 6 → A047295.P5352639374162182621.a m = (F m : ℤ) := by
    intro m hm
    interval_cases m
    · simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
      rw [hogf0]
      simp [hF]
    · simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
      rw [hogf1]
      simp [hF]
    · simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
      rw [hogf2]
      simp [hF]
    · simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
      rw [hogf3]
      simp [hF]
    · simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
      rw [hogf4]
      simp [hF]
    · simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
      rw [hogf5]
      simp [hF]
  have hC : ∀ m, A047295.P5352639374162182621.a m = (F m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m < 6
    · exact hCsmall m hm
    · have hrecC : A047295.P5352639374162182621.a m = A047295.P5352639374162182621.a (m - 1) + A047295.P5352639374162182621.a (m - 5) - A047295.P5352639374162182621.a (m - 6) := by
        have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] m (by simpa using (show 6 ≤ m by omega)) (by simpa using (show 7 ≤ m + 1 by omega))
        simp only [A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
        rw [h]
        simp [Finset.sum_range_succ] <;> ring
      rw [hrecC, ih (m - 1) (by omega), ih (m - 5) (by omega), ih (m - 6) (by omega)]
      have hm5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      rcases hm5 with h | h | h | h | h
      · have e1 : (m - 1) % 5 = 4 := by omega
        have e5 : (m - 5) % 5 = 0 := by omega
        have e6 : (m - 6) % 5 = 4 := by omega
        simp [hF, h, e1, e5, e6] <;> omega
      · have e1 : (m - 1) % 5 = 0 := by omega
        have e5 : (m - 5) % 5 = 1 := by omega
        have e6 : (m - 6) % 5 = 0 := by omega
        simp [hF, h, e1, e5, e6] <;> omega
      · have e1 : (m - 1) % 5 = 1 := by omega
        have e5 : (m - 5) % 5 = 2 := by omega
        have e6 : (m - 6) % 5 = 1 := by omega
        simp [hF, h, e1, e5, e6] <;> omega
      · have e1 : (m - 1) % 5 = 2 := by omega
        have e5 : (m - 5) % 5 = 3 := by omega
        have e6 : (m - 6) % 5 = 2 := by omega
        simp [hF, h, e1, e5, e6] <;> omega
      · have e1 : (m - 1) % 5 = 3 := by omega
        have e5 : (m - 5) % 5 = 4 := by omega
        have e6 : (m - 6) % 5 = 3 := by omega
        simp [hF, h, e1, e5, e6] <;> omega
  have ha_n : A047295.P2301354324761558882.a n = F n := by
    simp only [A047295.P2301354324761558882.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  simp only [A047295, Nat.add_sub_cancel]
  rw [ha_n, hC n]
