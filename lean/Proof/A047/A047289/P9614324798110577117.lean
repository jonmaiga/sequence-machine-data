import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^a(4-a(n-2))]` with `a(0)=0, a(1)=4, a(2)=2` -/
theorem A047289.P9614324798110577117.correct : A047289.P9614324798110577117.Spec := by
  have hf0 : P9614324798110577117.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 2] : List ℕ)
      (fun n f1 => 2 ^ f1 (4 - f1 (n - 2))) (n := 0) (by norm_num)
    simpa [P9614324798110577117.f1] using h
  have hf1 : P9614324798110577117.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 2] : List ℕ)
      (fun n f1 => 2 ^ f1 (4 - f1 (n - 2))) (n := 1) (by norm_num)
    simpa [P9614324798110577117.f1] using h
  have hf2 : P9614324798110577117.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 2] : List ℕ)
      (fun n f1 => 2 ^ f1 (4 - f1 (n - 2))) (n := 2) (by norm_num)
    simpa [P9614324798110577117.f1] using h
  have hstep : ∀ n, 3 ≤ n → 4 - P9614324798110577117.f1 (n - 2) < n →
      P9614324798110577117.f1 n =
        2 ^ P9614324798110577117.f1 (4 - P9614324798110577117.f1 (n - 2)) := by
    intro n hn3 harg
    have h1 : n - 2 < n := by omega
    have harg' : 4 - SequenceMachineLib.rec ([0, 4, 2] : List ℕ)
        (fun n f1 => 2 ^ f1 (4 - f1 (n - 2))) (n - 2) < n := harg
    have h := SequenceMachineLib.rec_of_le ([0, 4, 2] : List ℕ)
      (fun n f1 => 2 ^ f1 (4 - f1 (n - 2))) (n := n) hn3
    dsimp only at h
    rw [if_pos h1, if_pos harg'] at h
    simpa only [P9614324798110577117.f1] using h
  have hf3 : P9614324798110577117.f1 3 = 1 := by
    rw [hstep 3 (by norm_num) (by simp [hf1])]
    simp [hf1, hf0]
  have hf4 : P9614324798110577117.f1 4 = 4 := by
    rw [hstep 4 (by norm_num) (by simp [hf2])]
    simp [hf2]
  have hf5 : P9614324798110577117.f1 5 = 2 := by
    rw [hstep 5 (by norm_num) (by simp [hf3])]
    simp [hf3]
  have hformula : ∀ n, P9614324798110577117.f1 n =
      if n = 0 then 0 else if n % 3 = 1 then 4 else if n % 3 = 2 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · rw [hn0]; simp [hf0]
      by_cases hn1 : n = 1
      · rw [hn1]; simp [hf1]
      by_cases hn2 : n = 2
      · rw [hn2]; simp [hf2]
      by_cases hn3 : n = 3
      · rw [hn3]; simp [hf3]
      by_cases hn4 : n = 4
      · rw [hn4]; simp [hf4]
      by_cases hn5 : n = 5
      · rw [hn5]; simp [hf5]
      have hn6 : 6 ≤ n := by omega
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hfn2 := ih (n - 2) (by omega)
      have hn2ne : n - 2 ≠ 0 := by omega
      rcases hmod with hm | hm | hm
      · have hm2 : (n - 2) % 3 = 1 := by omega
        have hfval : P9614324798110577117.f1 (n - 2) = 4 := by
          rw [hfn2]; simp [hn2ne, hm2]
        have harg : 4 - P9614324798110577117.f1 (n - 2) < n := by
          rw [hfval]; omega
        rw [hstep n (by omega) harg, hfval]
        simp [hn0, hm, hf0]
      · have hm2 : (n - 2) % 3 = 2 := by omega
        have hfval : P9614324798110577117.f1 (n - 2) = 2 := by
          rw [hfn2]; simp [hn2ne, hm2]
        have harg : 4 - P9614324798110577117.f1 (n - 2) < n := by
          rw [hfval]; omega
        rw [hstep n (by omega) harg, hfval]
        simp [hn0, hm, hf2]
      · have hm2 : (n - 2) % 3 = 0 := by omega
        have hfval : P9614324798110577117.f1 (n - 2) = 1 := by
          rw [hfn2]; simp [hn2ne, hm2]
        have harg : 4 - P9614324798110577117.f1 (n - 2) < n := by
          rw [hfval]; omega
        rw [hstep n (by omega) harg, hfval]
        simp [hn0, hm, hf3]
  have hperiod : ∀ n, 4 ≤ n →
      P9614324798110577117.f1 n = P9614324798110577117.f1 (n - 3) := by
    intro n hn
    have hm : (n - 3) % 3 = n % 3 := by omega
    have hn0 : n ≠ 0 := by omega
    have hn30 : n - 3 ≠ 0 := by omega
    rw [hformula n, hformula (n - 3)]
    simp [hn0, hn30, hm]
  have hb0 : P5125561655512386469.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P5125561655512386469.a] using h
  have hb1 : P5125561655512386469.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P5125561655512386469.a] using h
  have hb2 : P5125561655512386469.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P5125561655512386469.a] using h
  have hb3 : P5125561655512386469.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P5125561655512386469.a] using h
  have hb_step : ∀ n, 4 ≤ n → P5125561655512386469.a n =
      P5125561655512386469.a (n - 1) + P5125561655512386469.a (n - 3) -
        P5125561655512386469.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hn
    simpa [P5125561655512386469.a, h1, h3, h4] using h
  have hA_succ : ∀ k, (P9614324798110577117.a (k + 1) : ℤ) =
      (P9614324798110577117.a k : ℤ) + (P9614324798110577117.f1 (k + 1) : ℤ) := by
    intro k
    have hnat : P9614324798110577117.a (k + 1) =
        P9614324798110577117.a k + P9614324798110577117.f1 (k + 1) := by
      simp only [P9614324798110577117.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ]
    exact_mod_cast hnat
  have key : ∀ n, (P9614324798110577117.a n : ℤ) =
      P5125561655512386469.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · rw [hn0]
        simp [P9614324798110577117.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, hf0, hb0]
      by_cases hn1 : n = 1
      · rw [hn1]
        simp [P9614324798110577117.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, hf0, hf1, hb1]
      by_cases hn2 : n = 2
      · rw [hn2]
        simp [P9614324798110577117.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, hf0, hf1, hf2, hb2]
      by_cases hn3 : n = 3
      · rw [hn3]
        simp [P9614324798110577117.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb3]
      have hn4 : 4 ≤ n := by omega
      have hAn : (P9614324798110577117.a n : ℤ) =
          (P9614324798110577117.a (n - 1) : ℤ) +
            (P9614324798110577117.f1 n : ℤ) := by
        have h := hA_succ (n - 1)
        rwa [show n - 1 + 1 = n by omega] at h
      have hAn3 : (P9614324798110577117.a (n - 3) : ℤ) =
          (P9614324798110577117.a (n - 4) : ℤ) +
            (P9614324798110577117.f1 (n - 3) : ℤ) := by
        have h := hA_succ (n - 4)
        rwa [show n - 4 + 1 = n - 3 by omega] at h
      rw [hb_step n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
        ← ih (n - 4) (by omega), hAn, hAn3, hperiod n hn4]
      ring
  intro n
  show (P9614324798110577117.a n : ℤ) = P5125561655512386469.a n
  exact key n
