import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6-a(n-1)*a(n-2)]` with `a(0)=2, a(1)=1, a(2)=1` -/
theorem A047339.P5966507813946211134.correct : A047339.P5966507813946211134.Spec := by
  show ∀ n, P5966507813946211134.a n = A047339 (n + 1)
  have hf0 : P5966507813946211134.f1 0 = 2 := by
    have h0 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 1, 1] (fun n f => 6 - f (n - 1) * f (n - 2)) (n := 0) (by decide)
    simpa [P5966507813946211134.f1] using h0
  have hf1 : P5966507813946211134.f1 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 1, 1] (fun n f => 6 - f (n - 1) * f (n - 2)) (n := 1) (by decide)
    simpa [P5966507813946211134.f1] using h1
  have hf2 : P5966507813946211134.f1 2 = 1 := by
    have h2 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 1, 1] (fun n f => 6 - f (n - 1) * f (n - 2)) (n := 2) (by decide)
    simpa [P5966507813946211134.f1] using h2
  have hf_rec : ∀ n, 3 ≤ n → P5966507813946211134.f1 n = 6 - P5966507813946211134.f1 (n - 1) * P5966507813946211134.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 1, 1] (fun n f => 6 - f (n - 1) * f (n - 2)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P5966507813946211134.f1, h1, h2] using h
  have hf3 : P5966507813946211134.f1 3 = 5 := by
    have h := hf_rec 3 (by norm_num)
    simpa [hf1, hf2] using h
  have hB0 : P14315633760646662671.a 0 = 2 := by
    have h0 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 9] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 0) (by decide)
    simpa [P14315633760646662671.a] using h0
  have hB1 : P14315633760646662671.a 1 = 3 := by
    have h1 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 9] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 1) (by decide)
    simpa [P14315633760646662671.a] using h1
  have hB2 : P14315633760646662671.a 2 = 4 := by
    have h2 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 9] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 2) (by decide)
    simpa [P14315633760646662671.a] using h2
  have hB3 : P14315633760646662671.a 3 = 9 := by
    have h3 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 9] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 3) (by decide)
    simpa [P14315633760646662671.a] using h3
  have hB_rec : ∀ n, 4 ≤ n → P14315633760646662671.a n = P14315633760646662671.a (n - 1) + P14315633760646662671.a (n - 3) - P14315633760646662671.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 4, 9] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P14315633760646662671.a, h1, h3, h4] using h
  have hf_form : ∀ n, 1 ≤ n → P5966507813946211134.f1 n = if n % 3 = 0 then (5 : ℤ) else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    by_cases hlt : n < 3
    · interval_cases n <;> simp [hf1, hf2]
    · have hn3 : 3 ≤ n := by omega
      rw [hf_rec n hn3, ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega)]
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · rw [if_neg (show ¬ ((n - 1) % 3 = 0) by omega), if_neg (show ¬ ((n - 2) % 3 = 0) by omega), if_pos h]
        norm_num
      · rw [if_pos (show (n - 1) % 3 = 0 by omega), if_neg (show ¬ ((n - 2) % 3 = 0) by omega), if_neg (show ¬ (n % 3 = 0) by omega)]
        norm_num
      · rw [if_neg (show ¬ ((n - 1) % 3 = 0) by omega), if_pos (show (n - 2) % 3 = 0 by omega), if_neg (show ¬ (n % 3 = 0) by omega)]
        norm_num
  have hf_period : ∀ n, 4 ≤ n → P5966507813946211134.f1 n = P5966507813946211134.f1 (n - 3) := by
    intro n hn
    rw [hf_form n (by omega), hf_form (n - 3) (by omega)]
    have hm : (n - 3) % 3 = n % 3 := by omega
    rw [hm]
  have ha_def : ∀ k, P5966507813946211134.a k = ∑ j ∈ Finset.range (k + 1), P5966507813946211134.f1 j := by
    intro k
    simp [P5966507813946211134.a]
  have ha_diff : ∀ n, 1 ≤ n → P5966507813946211134.f1 n = P5966507813946211134.a n - P5966507813946211134.a (n - 1) := by
    intro n hn
    rw [ha_def n, ha_def (n - 1), show (n - 1) + 1 = n by omega, Finset.sum_range_succ]
    ring
  have hmain : ∀ n, P5966507813946211134.a n = P14315633760646662671.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hlt : n < 4
    · interval_cases n <;> simp [ha_def, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hB0, hB1, hB2, hB3]
    · have hn4 : 4 ≤ n := by omega
      have hperiod : P5966507813946211134.f1 n = P5966507813946211134.f1 (n - 3) := hf_period n hn4
      have hdiff3 : P5966507813946211134.f1 (n - 3) = P5966507813946211134.a (n - 3) - P5966507813946211134.a (n - 4) := by
        have h := ha_diff (n - 3) (by omega)
        rwa [show n - 3 - 1 = n - 4 by omega] at h
      have han : P5966507813946211134.a n = P5966507813946211134.a (n - 1) + P5966507813946211134.f1 n := by
        rw [ha_diff n (by omega)]
        ring
      rw [han, hperiod, hdiff3, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega), hB_rec n hn4]
      ring
  intro n
  simpa [A047339] using hmain n
