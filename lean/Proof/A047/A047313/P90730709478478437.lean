import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((1+2x)/(1+x+x^2+x^3))]]+n` -/
theorem A047313.P90730709478478437.correct : A047313.P90730709478478437.Spec := by
  have hf_eq : ∀ m : ℕ, P90730709478478437.f2 m =
      SequenceMachineLib.ogf [1, 2] [1, 1, 1, 1] m := by
    intro m
    simp [P90730709478478437.f2]
  have hs_eq : ∀ m : ℕ, P90730709478478437.f1 m =
      ∑ j ∈ Finset.range (m + 1), P90730709478478437.f2 j := by
    intro m
    simp [P90730709478478437.f1]
  have ha_eq : ∀ m : ℕ, P90730709478478437.a m =
      (∑ j ∈ Finset.range (m + 1), P90730709478478437.f1 j) + (m : ℤ) := by
    intro m
    simp [P90730709478478437.a]
  have hn0 : ([1, 2] : List ℤ).getD 0 0 = 1 := rfl
  have hn1 : ([1, 2] : List ℤ).getD 1 0 = 2 := rfl
  have hn2 : ([1, 2] : List ℤ).getD 2 0 = 0 := rfl
  have hn3 : ([1, 2] : List ℤ).getD 3 0 = 0 := rfl
  have hn4 : ([1, 2] : List ℤ).getD 4 0 = 0 := rfl
  have hd1 : ([1, 1, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hd2 : ([1, 1, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hd3 : ([1, 1, 1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hd4 : ([1, 1, 1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hdenlen : ([1, 1, 1, 1] : List ℤ).length = 4 := rfl
  have hogf0 : SequenceMachineLib.ogf [1, 2] [1, 1, 1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    exact hn0
  have hogf1 : SequenceMachineLib.ogf [1, 2] [1, 1, 1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn1, hd1, hogf0]
  have hogf2 : SequenceMachineLib.ogf [1, 2] [1, 1, 1, 1] 2 = -2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn2, hd1, hd2, hogf0, hogf1]
  have hogf3 : SequenceMachineLib.ogf [1, 2] [1, 1, 1, 1] 3 = 0 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn3, hd1, hd2, hd3, hogf0, hogf1, hogf2]
  have hogf4 : SequenceMachineLib.ogf [1, 2] [1, 1, 1, 1] 4 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn4, hd1, hd2, hd3, hd4, hogf0, hogf1, hogf2, hogf3]
  have hf_0 : P90730709478478437.f2 0 = 1 := by
    rw [hf_eq 0]
    exact hogf0
  have hf_1 : P90730709478478437.f2 1 = 1 := by
    rw [hf_eq 1]
    exact hogf1
  have hf_2 : P90730709478478437.f2 2 = -2 := by
    rw [hf_eq 2]
    exact hogf2
  have hf_3 : P90730709478478437.f2 3 = 0 := by
    rw [hf_eq 3]
    exact hogf3
  have hf_4 : P90730709478478437.f2 4 = 1 := by
    rw [hf_eq 4]
    exact hogf4
  have hlag : ∀ m : ℕ, 3 ≤ m →
      P90730709478478437.f2 m = -P90730709478478437.f2 (m - 1) -
        P90730709478478437.f2 (m - 2) - P90730709478478437.f2 (m - 3) := by
    intro m hm
    rw [hf_eq m, hf_eq (m - 1), hf_eq (m - 2), hf_eq (m - 3)]
    have h := SequenceMachineLib.ogf_eq_lags ([1, 2] : List ℤ)
      ([1, 1, 1, 1] : List ℤ) m (by simp; omega) (by simp; omega)
    rw [h]
    norm_num [Finset.sum_range_succ, hdenlen, hd1, hd2, hd3] <;> ring
  have hs_succ : ∀ k : ℕ, P90730709478478437.f1 (k + 1) =
      P90730709478478437.f1 k + P90730709478478437.f2 (k + 1) := by
    intro k
    rw [hs_eq (k + 1), hs_eq k, Finset.sum_range_succ]
  have ha_succ : ∀ k : ℕ, P90730709478478437.a (k + 1) =
      P90730709478478437.a k + P90730709478478437.f1 (k + 1) + 1 := by
    intro k
    rw [ha_eq (k + 1), ha_eq k, Finset.sum_range_succ]
    push_cast
    ring
  have hs0 : P90730709478478437.f1 0 = 1 := by
    rw [hs_eq 0]
    norm_num [Finset.sum_range_succ, hf_0]
  have hs1 : P90730709478478437.f1 1 = 2 := by
    rw [hs_eq 1]
    norm_num [Finset.sum_range_succ, hf_0, hf_1]
  have hs2v : P90730709478478437.f1 2 = 0 := by
    rw [hs_eq 2]
    norm_num [Finset.sum_range_succ, hf_0, hf_1, hf_2]
  have hs3v : P90730709478478437.f1 3 = 0 := by
    rw [hs_eq 3]
    norm_num [Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3]
  have hs4v : P90730709478478437.f1 4 = 1 := by
    rw [hs_eq 4]
    norm_num [Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3, hf_4]
  have ha_val0 : P90730709478478437.a 0 = 1 := by
    rw [ha_eq 0]
    norm_num [Finset.sum_range_succ, hs0]
  have ha_val1 : P90730709478478437.a 1 = 4 := by
    rw [ha_eq 1]
    norm_num [Finset.sum_range_succ, hs0, hs1]
  have ha_val2 : P90730709478478437.a 2 = 5 := by
    rw [ha_eq 2]
    norm_num [Finset.sum_range_succ, hs0, hs1, hs2v]
  have ha_val3 : P90730709478478437.a 3 = 6 := by
    rw [ha_eq 3]
    norm_num [Finset.sum_range_succ, hs0, hs1, hs2v, hs3v]
  have ha_val4 : P90730709478478437.a 4 = 8 := by
    rw [ha_eq 4]
    norm_num [Finset.sum_range_succ, hs0, hs1, hs2v, hs3v, hs4v]
  have ha_rec : ∀ k : ℕ, P90730709478478437.a (k + 5) =
      P90730709478478437.a (k + 4) + P90730709478478437.a (k + 1) -
        P90730709478478437.a k := by
    intro k
    have hlag5 := hlag (k + 5) (by omega)
    rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega] at hlag5
    have hs_step2 : P90730709478478437.f1 (k + 2) =
        P90730709478478437.f1 (k + 1) + P90730709478478437.f2 (k + 2) :=
      hs_succ (k + 1)
    have hs_step3 : P90730709478478437.f1 (k + 3) =
        P90730709478478437.f1 (k + 2) + P90730709478478437.f2 (k + 3) :=
      hs_succ (k + 2)
    have hs_step4 : P90730709478478437.f1 (k + 4) =
        P90730709478478437.f1 (k + 3) + P90730709478478437.f2 (k + 4) :=
      hs_succ (k + 3)
    have hs_step5 : P90730709478478437.f1 (k + 5) =
        P90730709478478437.f1 (k + 4) + P90730709478478437.f2 (k + 5) :=
      hs_succ (k + 4)
    have hS : P90730709478478437.f1 (k + 5) = P90730709478478437.f1 (k + 1) := by
      rw [hs_step5, hs_step4, hs_step3, hs_step2, hlag5]
      ring
    have ha5 : P90730709478478437.a (k + 5) =
        P90730709478478437.a (k + 4) + P90730709478478437.f1 (k + 5) + 1 :=
      ha_succ (k + 4)
    have ha1 : P90730709478478437.a (k + 1) =
        P90730709478478437.a k + P90730709478478437.f1 (k + 1) + 1 :=
      ha_succ k
    rw [ha5, ha1, hS]
    ring
  have hb_eq : ∀ m : ℕ, A047313.P15827640588781624304.a m =
      SequenceMachineLib.rec ([1, 4, 5, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m :=
    fun m => rfl
  have hb_val0 : A047313.P15827640588781624304.a 0 = 1 := by
    rw [hb_eq 0, SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by norm_num)]
    rfl
  have hb_val1 : A047313.P15827640588781624304.a 1 = 4 := by
    rw [hb_eq 1, SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by norm_num)]
    rfl
  have hb_val2 : A047313.P15827640588781624304.a 2 = 5 := by
    rw [hb_eq 2, SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by norm_num)]
    rfl
  have hb_val3 : A047313.P15827640588781624304.a 3 = 6 := by
    rw [hb_eq 3, SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by norm_num)]
    rfl
  have hb_val4 : A047313.P15827640588781624304.a 4 = 8 := by
    rw [hb_eq 4, SequenceMachineLib.rec_of_lt _ _
      (show (4 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by norm_num)]
    rfl
  have hb_rec : ∀ k : ℕ, A047313.P15827640588781624304.a (k + 5) =
      A047313.P15827640588781624304.a (k + 4) +
        A047313.P15827640588781624304.a (k + 1) -
        A047313.P15827640588781624304.a k := by
    intro k
    rw [hb_eq (k + 5), SequenceMachineLib.rec_of_le _ _ (by simp)]
    simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 4 = k + 1 by omega,
      show k + 5 - 5 = k by omega, show k + 4 < k + 5 by omega,
      show k + 1 < k + 5 by omega, show k < k + 5 by omega, if_true, ← hb_eq]
  have hkey : ∀ n : ℕ, P90730709478478437.a n =
      A047313.P15827640588781624304.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn5 : n < 5
    · interval_cases n <;> simp [ha_val0, ha_val1, ha_val2, ha_val3, ha_val4,
        hb_val0, hb_val1, hb_val2, hb_val3, hb_val4]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
      rw [ha_rec k, hb_rec k, ih (k + 4) (by omega), ih (k + 1) (by omega),
        ih k (by omega)]
  have htarget : ∀ m : ℕ, A047313 (m + 1) =
      A047313.P15827640588781624304.a m := by
    intro m
    rfl
  intro n
  rw [htarget n]
  exact hkey n
