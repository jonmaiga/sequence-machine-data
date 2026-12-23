import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*n-∑[ceil(sqrt(n%4))]` -/
theorem A047340.P9514547280721162388.correct : A047340.P9514547280721162388.Spec := by
  intro n
  have hc0 : ⌈Real.sqrt (0 : ℝ)⌉ = (0 : ℤ) := by simp
  have hc1 : ⌈Real.sqrt (1 : ℝ)⌉ = (1 : ℤ) := by simp
  have hlow2 : (1 : ℝ) < Real.sqrt (2 : ℝ) := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ (1 : ℝ) ^ 2 by norm_num)
      (show (1 : ℝ) ^ 2 < (2 : ℝ) by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)] at h
  have hhigh2 : Real.sqrt (2 : ℝ) ≤ (2 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) by norm_num)] at h
  have hlow3 : (1 : ℝ) < Real.sqrt (3 : ℝ) := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ (1 : ℝ) ^ 2 by norm_num)
      (show (1 : ℝ) ^ 2 < (3 : ℝ) by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)] at h
  have hhigh3 : Real.sqrt (3 : ℝ) ≤ (2 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) by norm_num)] at h
  have hc2 : ⌈Real.sqrt (2 : ℝ)⌉ = (2 : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hc3 : ⌈Real.sqrt (3 : ℝ)⌉ = (2 : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf_eq : ∀ j : ℕ, P9514547280721162388.f1 j =
      if j % 4 = 0 then (0 : ℤ) else if j % 4 = 1 then (1 : ℤ) else (2 : ℤ) := by
    intro j
    have hlt : j % 4 < 4 := Nat.mod_lt j (by norm_num)
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · simp [P9514547280721162388.f1, h, hc0]
    · simp [P9514547280721162388.f1, h, hc1]
    · simp [P9514547280721162388.f1, h, hc2]
    · simp [P9514547280721162388.f1, h, hc3]
  have hf0 : P9514547280721162388.f1 0 = (0 : ℤ) := by simp [hf_eq]
  have hf1 : P9514547280721162388.f1 1 = (1 : ℤ) := by simp [hf_eq]
  have hf2 : P9514547280721162388.f1 2 = (2 : ℤ) := by simp [hf_eq]
  have hf3 : P9514547280721162388.f1 3 = (2 : ℤ) := by simp [hf_eq]
  have hf4 : P9514547280721162388.f1 4 = (0 : ℤ) := by simp [hf_eq]
  have hfper : ∀ j : ℕ, P9514547280721162388.f1 (j + 4) =
      P9514547280721162388.f1 j := by
    intro j
    have hmod : (j + 4) % 4 = j % 4 := by omega
    simp [hf_eq, hmod]
  have ha_succ : ∀ k : ℕ, P9514547280721162388.a (k + 1) =
      P9514547280721162388.a k + (3 - P9514547280721162388.f1 (k + 1)) := by
    intro k
    simp only [P9514547280721162388.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have ha_rec : ∀ n : ℕ, 5 ≤ n → P9514547280721162388.a n =
      P9514547280721162388.a (n - 1) + P9514547280721162388.a (n - 4) -
        P9514547280721162388.a (n - 5) := by
    intro n hn
    have e1 : P9514547280721162388.a n =
        P9514547280721162388.a (n - 1) + (3 - P9514547280721162388.f1 n) := by
      have h := ha_succ (n - 1)
      rwa [show n - 1 + 1 = n by omega] at h
    have e2 : P9514547280721162388.a (n - 4) =
        P9514547280721162388.a (n - 5) + (3 - P9514547280721162388.f1 (n - 4)) := by
      have h := ha_succ (n - 5)
      rwa [show n - 5 + 1 = n - 4 by omega] at h
    have hper : P9514547280721162388.f1 n =
        P9514547280721162388.f1 (n - 4) := by
      have h := hfper (n - 4)
      rwa [show n - 4 + 4 = n by omega] at h
    rw [e1, e2, hper]
    ring
  have hB_rec : ∀ n : ℕ, 5 ≤ n → P7029948353706989535.a n =
      P7029948353706989535.a (n - 1) + P7029948353706989535.a (n - 4) -
        P7029948353706989535.a (n - 5) := by
    intro n hn
    have hlen : ([0, 2, 3, 4, 7] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    have i1 : n - 1 < n := by omega
    have i4 : n - 4 < n := by omega
    have i5 : n - 5 < n := by omega
    simpa [P7029948353706989535.a, i1, i4, i5] using h
  have hB0 : P7029948353706989535.a 0 = (0 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [P7029948353706989535.a] using h
  have hB1 : P7029948353706989535.a 1 = (2 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [P7029948353706989535.a] using h
  have hB2 : P7029948353706989535.a 2 = (3 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [P7029948353706989535.a] using h
  have hB3 : P7029948353706989535.a 3 = (4 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [P7029948353706989535.a] using h
  have hB4 : P7029948353706989535.a 4 = (7 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [P7029948353706989535.a] using h
  have ha0 : P9514547280721162388.a 0 = (0 : ℤ) := by
    simp [P9514547280721162388.a, Finset.sum_range_succ, hf0]
  have ha1 : P9514547280721162388.a 1 = (2 : ℤ) := by
    simp [P9514547280721162388.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P9514547280721162388.a 2 = (3 : ℤ) := by
    simp [P9514547280721162388.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P9514547280721162388.a 3 = (4 : ℤ) := by
    simp [P9514547280721162388.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha4 : P9514547280721162388.a 4 = (7 : ℤ) := by
    simp [P9514547280721162388.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have key : ∀ n : ℕ, P9514547280721162388.a n = P7029948353706989535.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn5 : n < 5
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, hB0, hB1, hB2, hB3, hB4]
    · have hn : 5 ≤ n := by omega
      rw [ha_rec n hn, hB_rec n hn, ih (n - 1) (by omega), ih (n - 4) (by omega),
        ih (n - 5) (by omega)]
  have hR : A047340 (n + 1) = P7029948353706989535.a n := by
    have hsub : n + 1 - 1 = n := by omega
    simp [A047340, hsub]
  rw [hR]
  exact key n
