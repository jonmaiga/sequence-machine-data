import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A008591(n)%A063087(n+1)` -/
theorem A047354.P13896350067374950351.correct : A047354.P13896350067374950351.Spec := by
  intro n
  have hper_cos : ∀ (x : ℝ) (t : ℕ), Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro x t
    induction t with
    | zero => simp
    | succ k ih =>
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [heq, Real.cos_add_two_pi, ih]
  have hper_sin : ∀ (x : ℝ) (t : ℕ), Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x t
    induction t with
    | zero => simp
    | succ k ih =>
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [heq, Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add, Real.cos_pi_div_three, Real.cos_pi, Real.sin_pi_div_three, Real.sin_pi]
    ring
  have hsin43 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi, Real.cos_pi_div_three, Real.sin_pi]
    ring
  have hex : ∀ m : ℕ, ∃ t : ℕ, m = 3 * t ∨ m = 3 * t + 1 ∨ m = 3 * t + 2 := by
    intro m
    refine ⟨m / 3, ?_⟩
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hdm := Nat.div_add_mod m 3
    rcases hmod with h | h | h
    · left
      omega
    · right
      left
      omega
    · right
      right
      omega
  have hO : ∀ k, SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] k = if k = 0 then 1 else 10 * ((k / 3 : ℕ) : ℤ) + 4 * ((k % 3 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · have o0 : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] 0 = 1 := by
        simp [SequenceMachineLib.ogf_zero]
      have o1 : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] 1 = 4 := by
        rw [SequenceMachineLib.ogf_apply]
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero, o0]
      have o2 : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] 2 = 8 := by
        rw [SequenceMachineLib.ogf_apply]
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero, o0, o1]
      have o3 : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] 3 = 10 := by
        rw [SequenceMachineLib.ogf_apply]
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero, o0, o1, o2]
      have o4 : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] 4 = 14 := by
        rw [SequenceMachineLib.ogf_apply]
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero, o0, o1, o2, o3]
      interval_cases k <;> simp [o0, o1, o2, o3, o4]
    · have hk5 : 5 ≤ k := by omega
      have hrec : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] k = SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] (k - 1) + SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] (k - 3) - SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] (k - 4) := by
        have h := SequenceMachineLib.ogf_eq_lags [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] k (by norm_num; omega) (by norm_num; omega)
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at h
        linarith
      rw [hrec, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega), if_neg (show k ≠ 0 by omega), if_neg (show k - 1 ≠ 0 by omega), if_neg (show k - 3 ≠ 0 by omega), if_neg (show k - 4 ≠ 0 by omega)]
      omega
  have hround : ∀ (z : ℤ) (x : ℝ), x = (z : ℝ) → 0 ≤ z → SequenceMachineLib.roundAway x = z := by
    intro z x hx hz
    rw [hx]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz), Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hR : ∀ n, A047354 (n + 1) = 7 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by
    intro n
    obtain ⟨t, hn | hn | hn⟩ := hex n
    · have hcos : Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
        have harg : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by
          rw [hn]
          push_cast
          ring
        rw [harg, hper_cos, hcos23]
      have hsin : Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
        have harg : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by
          rw [hn]
          push_cast
          ring
        rw [harg, hper_sin, hsin23]
      have hd : (3 * t) / 3 = t := by omega
      have hm : (3 * t) % 3 = 0 := by omega
      simp only [A047354, A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hcos, hsin, hn, hd, hm]
      refine hround _ _ ?_ ?_
      · push_cast
        have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hs]
      · omega
    · have hcos : Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
        have harg : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by
          rw [hn]
          push_cast
          ring
        rw [harg, hper_cos, hcos43]
      have hsin : Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) = -Real.sqrt 3 / 2 := by
        have harg : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by
          rw [hn]
          push_cast
          ring
        rw [harg, hper_sin, hsin43]
      have hd : (3 * t + 1) / 3 = t := by omega
      have hm : (3 * t + 1) % 3 = 1 := by omega
      simp only [A047354, A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hcos, hsin, hn, hd, hm]
      refine hround _ _ ?_ ?_
      · push_cast
        have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hs]
      · omega
    · have hcos : Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) = 1 := by
        have harg : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 0 + ((t + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          rw [hn]
          push_cast
          ring
        rw [harg, hper_cos]
        simp
      have hsin : Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) = 0 := by
        have harg : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 0 + ((t + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          rw [hn]
          push_cast
          ring
        rw [harg, hper_sin]
        simp
      have hd : (3 * t + 2) / 3 = t := by omega
      have hm : (3 * t + 2) % 3 = 2 := by omega
      simp only [A047354, A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hcos, hsin, hn, hd, hm]
      refine hround _ _ ?_ ?_
      · push_cast
        linarith
      · omega
  have htmod_nat : ∀ a b : ℕ, Int.tmod (a : ℤ) (b : ℤ) = ((a % b : ℕ) : ℤ) := by
    intro a b
    rfl
  have hL : ∀ n, P13896350067374950351.a n = 7 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by
    intro n
    obtain ⟨t, hn | hn | hn⟩ := hex n
    · by_cases ht0 : t = 0
      · subst ht0
        have hn0 : n = 0 := by simp [hn]
        subst hn0
        simp [P13896350067374950351.a, A008591, A063087, A008591.P8937864482545511630.a, A063087.P5783863079483175208.a, SequenceMachineLib.ogf_zero]
      · have hn0 : n ≠ 0 := by omega
        have hd : (3 * t) / 3 = t := by omega
        have hm : (3 * t) % 3 = 0 := by omega
        have hOnat : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] n = ((10 * t : ℕ) : ℤ) := by
          rw [hO n, if_neg hn0, hn, hd, hm]
          push_cast
          ring
        have hmod : (9 * n) % (10 * t) = 7 * t := by
          rw [hn, show 9 * (3 * t) = (7 * t) + 2 * (10 * t) by ring, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hmain : P13896350067374950351.a n = Int.tmod ((9 * n : ℕ) : ℤ) (SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] n) := by
          simp only [P13896350067374950351.a, A008591, A063087, A008591.P8937864482545511630.a, A063087.P5783863079483175208.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
        rw [hmain, hOnat, htmod_nat, hmod, hn, hd, hm]
        push_cast
        ring
    · have hn0 : n ≠ 0 := by omega
      have hd : (3 * t + 1) / 3 = t := by omega
      have hm : (3 * t + 1) % 3 = 1 := by omega
      have hOnat : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] n = ((10 * t + 4 : ℕ) : ℤ) := by
        rw [hO n, if_neg hn0, hn, hd, hm]
        push_cast
        ring
      have hmod : (9 * n) % (10 * t + 4) = 7 * t + 1 := by
        rw [hn, show 9 * (3 * t + 1) = (7 * t + 1) + 2 * (10 * t + 4) by ring, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hmain : P13896350067374950351.a n = Int.tmod ((9 * n : ℕ) : ℤ) (SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] n) := by
        simp only [P13896350067374950351.a, A008591, A063087, A008591.P8937864482545511630.a, A063087.P5783863079483175208.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hmain, hOnat, htmod_nat, hmod, hn, hd, hm]
      push_cast
      ring
    · have hn0 : n ≠ 0 := by omega
      have hd : (3 * t + 2) / 3 = t := by omega
      have hm : (3 * t + 2) % 3 = 2 := by omega
      have hOnat : SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] n = ((10 * t + 8 : ℕ) : ℤ) := by
        rw [hO n, if_neg hn0, hn, hd, hm]
        push_cast
        ring
      have hmod : (9 * n) % (10 * t + 8) = 7 * t + 2 := by
        rw [hn, show 9 * (3 * t + 2) = (7 * t + 2) + 2 * (10 * t + 8) by ring, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hmain : P13896350067374950351.a n = Int.tmod ((9 * n : ℕ) : ℤ) (SequenceMachineLib.ogf [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] n) := by
        simp only [P13896350067374950351.a, A008591, A063087, A008591.P8937864482545511630.a, A063087.P5783863079483175208.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hmain, hOnat, htmod_nat, hmod, hn, hd, hm]
      push_cast
      ring
  rw [hL n, hR n]
