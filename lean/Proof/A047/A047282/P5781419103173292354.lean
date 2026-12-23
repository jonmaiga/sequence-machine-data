import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=2` -/
theorem A047282.P5781419103173292354.correct : A047282.P5781419103173292354.Spec := by
  intro n
  have hf : ∀ k : ℕ, P5781419103173292354.f1 k = if k = 0 then 1 else if k % 3 = 1 then 2 else if k % 3 = 2 then 3 else 2 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k
      · have hlen : (0 : ℕ) < ([1, 2, 3, 2] : List ℕ).length := by decide
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2] (fun n f1 => f1 (n - 3)) (n := 0) hlen
        simpa [P5781419103173292354.f1] using h
      · have hlen : (1 : ℕ) < ([1, 2, 3, 2] : List ℕ).length := by decide
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2] (fun n f1 => f1 (n - 3)) (n := 1) hlen
        simpa [P5781419103173292354.f1] using h
      · have hlen : (2 : ℕ) < ([1, 2, 3, 2] : List ℕ).length := by decide
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2] (fun n f1 => f1 (n - 3)) (n := 2) hlen
        simpa [P5781419103173292354.f1] using h
      · have hlen : (3 : ℕ) < ([1, 2, 3, 2] : List ℕ).length := by decide
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2] (fun n f1 => f1 (n - 3)) (n := 3) hlen
        simpa [P5781419103173292354.f1] using h
    · have hk4 : 4 ≤ k := by omega
      have hlen : ([1, 2, 3, 2] : List ℕ).length ≤ k := by
        show (4 : ℕ) ≤ k
        omega
      have hlt : k - 3 < k := by omega
      have h2 : P5781419103173292354.f1 k = P5781419103173292354.f1 (k - 3) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 2, 3, 2] (fun n f1 => f1 (n - 3)) (n := k) hlen
        simpa [P5781419103173292354.f1, hlt] using h
      rw [h2, ih (k - 3) (by omega)]
      have hmod : (k - 3) % 3 = k % 3 := by omega
      have hk0 : k ≠ 0 := by omega
      have hk30 : k - 3 ≠ 0 := by omega
      rw [if_neg hk30, if_neg hk0, hmod]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have h1 : 3 * (m / 3) ≤ m := by omega
    have h2 : m < 3 * (m / 3) + 3 := by omega
    rw [Int.floor_eq_iff]
    constructor
    · have h1q : (3 : ℚ) * (((m / 3 : ℕ) : ℤ) : ℚ) ≤ (m : ℚ) := by
        exact_mod_cast h1
      linarith
    · have h2q : (m : ℚ) < (3 : ℚ) * (((m / 3 : ℕ) : ℤ) : ℚ) + 3 := by
        exact_mod_cast h2
      linarith
  have hs : ∀ n : ℕ, (((∑ j ∈ Finset.range (n + 1), P5781419103173292354.f1 j) : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) - 1 + ⌊((n + 1 : ℕ) : ℚ) / 3⌋ := by
    intro n
    induction n with
    | zero =>
      rw [hfloor (0 + 1)]
      simp [hf 0]
    | succ k ih =>
      have hsumcast : (((∑ j ∈ Finset.range (k + 1 + 1), P5781419103173292354.f1 j) : ℕ) : ℤ) = (((∑ j ∈ Finset.range (k + 1), P5781419103173292354.f1 j) : ℕ) : ℤ) + ((P5781419103173292354.f1 (k + 1) : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ]
        push_cast; ring
      rw [hsumcast, ih, hfloor (k + 1), hfloor (k + 1 + 1)]
      have hcases : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
      rcases hcases with hc | hc | hc
      · have hfval : P5781419103173292354.f1 (k + 1) = 2 := by
          rw [hf (k + 1)]
          simp [hc]
        have hdiv : (k + 1 + 1) / 3 = (k + 1) / 3 := by omega
        rw [hfval, hdiv]
        push_cast; ring
      · have hfval : P5781419103173292354.f1 (k + 1) = 2 := by
          rw [hf (k + 1)]
          simp [hc]
        have hdiv : (k + 1 + 1) / 3 = (k + 1) / 3 := by omega
        rw [hfval, hdiv]
        push_cast; ring
      · have hfval : P5781419103173292354.f1 (k + 1) = 3 := by
          rw [hf (k + 1)]
          simp [hc]
        have hdiv : (k + 1 + 1) / 3 = (k + 1) / 3 + 1 := by omega
        rw [hfval, hdiv]
        push_cast; ring
  have ha : (P5781419103173292354.a n : ℤ) = (((∑ j ∈ Finset.range (n + 1), P5781419103173292354.f1 j) : ℕ) : ℤ) := by
    simp only [P5781419103173292354.a, SequenceMachineLib.memo_apply]
  rw [ha, hs n]
  simp only [A047282, A047282.P12566216436458773350.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast; ring_nf
