import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(((n-1)%5+2)/4)]` -/
theorem A047302.P18220575098199571857.correct : A047302.P18220575098199571857.Spec := by
  have hfchar : ∀ n : ℕ, 1 ≤ n →
      P18220575098199571857.f1 n =
        ⌈((((n - 1) % 5 : ℕ) : ℚ) + 2) / 4⌉ := by
    intro n hn
    have ht : Int.tmod ((n : ℤ) - 1) 5 = (((n - 1) % 5 : ℕ) : ℤ) := by
      have e : ((n : ℤ) - 1) = (((n - 1 : ℕ)) : ℤ) := by
        simp [Nat.cast_sub hn]
      rw [e]
      first
      | exact (Int.ofNat_tmod (n - 1) 5).symm
      | exact Int.ofNat_tmod (n - 1) 5
    simp only [P18220575098199571857.f1, SequenceMachineLib.memo_apply]
    rw [ht]
    simp only [Int.cast_natCast]
  have hf_val0 : P18220575098199571857.f1 0 = 1 := by
    have ht : Int.tmod (((0 : ℕ) : ℤ) - 1) 5 = -1 := by decide
    simp only [P18220575098199571857.f1, SequenceMachineLib.memo_apply, ht]
    norm_num
  have hf_val1 : P18220575098199571857.f1 1 = 1 := by
    rw [hfchar 1 (by norm_num)]
    norm_num
  have hf_val2 : P18220575098199571857.f1 2 = 1 := by
    rw [hfchar 2 (by norm_num)]
    norm_num
  have hf_val3 : P18220575098199571857.f1 3 = 1 := by
    rw [hfchar 3 (by norm_num)]
    norm_num
  have hf_val4 : P18220575098199571857.f1 4 = 2 := by
    rw [hfchar 4 (by norm_num)]
    norm_num
  have hf_val5 : P18220575098199571857.f1 5 = 2 := by
    rw [hfchar 5 (by norm_num)]
    norm_num
  have hfper : ∀ m : ℕ, 1 ≤ m →
      P18220575098199571857.f1 (m + 5) = P18220575098199571857.f1 m := by
    intro m hm
    rw [hfchar (m + 5) (by omega), hfchar m hm]
    have e : m + 5 - 1 = (m - 1) + 5 := by omega
    rw [e, Nat.add_mod_right]
  have ha_step : ∀ k : ℕ,
      P18220575098199571857.a (k + 1) =
        P18220575098199571857.a k + P18220575098199571857.f1 (k + 1) := by
    intro k
    simp only [P18220575098199571857.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have ha_val0 : P18220575098199571857.a 0 = 1 := by
    simp [P18220575098199571857.a, hf_val0]
  have ha_val1 : P18220575098199571857.a 1 = 2 := by
    simp [P18220575098199571857.a, Finset.sum_range_succ, hf_val0, hf_val1]
  have ha_val2 : P18220575098199571857.a 2 = 3 := by
    simp [P18220575098199571857.a, Finset.sum_range_succ, hf_val0, hf_val1, hf_val2]
  have ha_val3 : P18220575098199571857.a 3 = 4 := by
    simp [P18220575098199571857.a, Finset.sum_range_succ, hf_val0, hf_val1, hf_val2,
      hf_val3]
  have ha_val4 : P18220575098199571857.a 4 = 6 := by
    simp [P18220575098199571857.a, Finset.sum_range_succ, hf_val0, hf_val1, hf_val2,
      hf_val3, hf_val4]
  have ha_val5 : P18220575098199571857.a 5 = 8 := by
    simp [P18220575098199571857.a, Finset.sum_range_succ, hf_val0, hf_val1, hf_val2,
      hf_val3, hf_val4, hf_val5]
  have hb_val0 :
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb_val1 :
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_val0]
  have hb_val2 :
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_val0, hb_val1]
  have hb_val3 :
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_val0, hb_val1, hb_val2]
  have hb_val4 :
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_val0, hb_val1, hb_val2, hb_val3]
  have hb_val5 :
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_val0, hb_val1, hb_val2, hb_val3, hb_val4]
  have hBrec : ∀ n : ℕ, 6 ≤ n →
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] n (by simpa using hn) (by simp; omega)
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have key : ∀ n : ℕ, P18220575098199571857.a n =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn6 : n < 6
    · interval_cases n <;>
        simp [ha_val0, ha_val1, ha_val2, ha_val3, ha_val4, ha_val5,
          hb_val0, hb_val1, hb_val2, hb_val3, hb_val4, hb_val5]
    · have hn6le : 6 ≤ n := by omega
      have step_n : P18220575098199571857.a n =
          P18220575098199571857.a (n - 1) + P18220575098199571857.f1 n := by
        have h := ha_step (n - 1)
        have e : n - 1 + 1 = n := by omega
        rwa [e] at h
      have step_n5 : P18220575098199571857.a (n - 5) =
          P18220575098199571857.a (n - 6) + P18220575098199571857.f1 (n - 5) := by
        have h := ha_step (n - 6)
        have e : n - 6 + 1 = n - 5 := by omega
        rwa [e] at h
      have hfn : P18220575098199571857.f1 n = P18220575098199571857.f1 (n - 5) := by
        have h := hfper (n - 5) (by omega)
        have e : n - 5 + 5 = n := by omega
        rwa [e] at h
      have ih1 := ih (n - 1) (by omega)
      have ih5 := ih (n - 5) (by omega)
      have ih6 := ih (n - 6) (by omega)
      rw [hBrec n hn6le, ← ih1, ← ih5, ← ih6]
      linarith [step_n, step_n5, hfn]
  intro n
  rw [key n]
  simp [A047302, A047302.P12476542973897248559.a]
