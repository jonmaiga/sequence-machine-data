import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[A257181(n)]²]+n` -/
theorem A047302.P5285886432650326673.correct : A047302.P5285886432650326673.Spec := by
  have hBdef : ∀ k, A257181 k = SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] k := fun k => rfl
  have hCdef : ∀ k, A047302 (k + 1) = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] k := fun k => rfl
  have hLdef : ∀ k, P5285886432650326673.a k = (∑ j ∈ Finset.range (k + 1), (∑ i ∈ Finset.range (j + 1), A257181 i) ^ 2) + (k : ℤ) := fun k => rfl
  have hb0 : SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] 1 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] 2 = 0 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] 3 = 0 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] 4 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [1, -1, 0, 0, 1, -1] [1, 0, 0, 0, 0, 1] 5 = -2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hbA0 : A257181 0 = 1 := hb0
  have hbA1 : A257181 1 = -1 := hb1
  have hbA2 : A257181 2 = 0 := hb2
  have hbA3 : A257181 3 = 0 := hb3
  have hbA4 : A257181 4 = 1 := hb4
  have hbA5 : A257181 5 = -2 := hb5
  have hc0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hc1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hc0]
  have hc2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hc0, hc1]
  have hc3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hc0, hc1, hc2]
  have hc4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hc0, hc1, hc2, hc3]
  have hc5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hc0, hc1, hc2, hc3, hc4]
  have hbrec : ∀ n, 6 ≤ n → A257181 n = -A257181 (n - 5) := by
    intro n hn
    have hl1 : ([1, -1, 0, 0, 1, -1] : List ℤ).length ≤ n := hn
    have hl2 : ([1, 0, 0, 0, 0, 1] : List ℤ).length ≤ n + 1 := by
      show 6 ≤ n + 1
      omega
    rw [hBdef n, hBdef (n - 5), SequenceMachineLib.ogf_eq_lags _ _ n hl1 hl2]
    simp [Finset.sum_range_succ] <;> ring
  have hCrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hl1 : ([1, 1, 1, 1, 2, 1] : List ℤ).length ≤ n := hn
    have hl2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    rw [SequenceMachineLib.ogf_eq_lags _ _ n hl1 hl2]
    simp [Finset.sum_range_succ] <;> ring
  have hBform : ∀ n, 1 ≤ n → A257181 n = if n % 10 = 0 then (2 : ℤ) else if n % 10 = 1 then -1 else if n % 10 = 4 then 1 else if n % 10 = 5 then -2 else if n % 10 = 6 then 1 else if n % 10 = 9 then -1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hsmall : n ≤ 5
      · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [hbA1, hbA2, hbA3, hbA4, hbA5]
      · have hn6 : 6 ≤ n := by omega
        rw [hbrec n hn6, ih (n - 5) (by omega) (by omega)]
        have hm : (n - 5) % 10 = (n % 10 + 5) % 10 := by omega
        rw [hm]
        have hcases : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h <;> norm_num [h]
  have hSform : ∀ n, (∑ j ∈ Finset.range (n + 1), A257181 j) = if n % 10 = 0 then (1 : ℤ) else if n % 10 = 4 then 1 else if n % 10 = 5 then -1 else if n % 10 = 9 then -1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hsmall : n ≤ 5
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Finset.sum_range_succ, hbA0, hbA1, hbA2, hbA3, hbA4, hbA5]
      · have ihS := ih (n - 1) (by omega)
        have ihB := hBform n (by omega)
        have hsum : (∑ j ∈ Finset.range (n + 1), A257181 j) = (∑ j ∈ Finset.range ((n - 1) + 1), A257181 j) + A257181 n := by
          have e : (n - 1) + 1 = n := by omega
          rw [e]
          exact Finset.sum_range_succ _ _
        rw [hsum, ihS, ihB]
        have hm : (n - 1) % 10 = (n % 10 + 9) % 10 := by omega
        rw [hm]
        have hcases : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h <;> norm_num [h]
  have hfper : ∀ n, 5 ≤ n → (∑ j ∈ Finset.range (n + 1), A257181 j) ^ 2 = (∑ j ∈ Finset.range ((n - 5) + 1), A257181 j) ^ 2 := by
    intro n hn
    rw [hSform n, hSform (n - 5)]
    have hm : (n - 5) % 10 = (n % 10 + 5) % 10 := by omega
    rw [hm]
    have hcases : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h <;> norm_num [h]
  have hstep : ∀ k, 1 ≤ k → P5285886432650326673.a k = P5285886432650326673.a (k - 1) + ((∑ i ∈ Finset.range (k + 1), A257181 i) ^ 2 + 1) := by
    intro k hk
    rw [hLdef k, hLdef (k - 1)]
    have e : (k - 1) + 1 = k := by omega
    rw [e]
    rw [Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range (j + 1), A257181 i) ^ 2) k]
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hcast]
    ring
  have hLrec : ∀ n, 6 ≤ n → P5285886432650326673.a n = P5285886432650326673.a (n - 1) + P5285886432650326673.a (n - 5) - P5285886432650326673.a (n - 6) := by
    intro n hn
    have h1 := hstep n (by omega)
    have h5 := hstep (n - 5) (by omega)
    have hf := hfper n (by omega)
    have e : (n - 5) - 1 = n - 6 := by omega
    rw [e] at h5
    linarith
  have hmain : ∀ n, P5285886432650326673.a n = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hsmall : n ≤ 5
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hLdef, Finset.sum_range_succ, hSform, hc0, hc1, hc2, hc3, hc4, hc5]
      · have hn6 : 6 ≤ n := by omega
        rw [hLrec n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega), hCrec n hn6]
  intro n
  rw [hCdef n]
  exact hmain n
