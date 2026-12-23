import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047223.P13972390283796607779.correct : A047223.P13972390283796607779.Spec := by
  intro n
  have hf : ∀ k : ℕ, P13972390283796607779.f1 k =
      if k % 3 = 0 ∧ k ≠ 0 then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on
    next k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · have hlen : (0 : ℕ) < ([1, 1, 1, 3] : List ℕ).length := by
            show (0 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
            (fun n f1 => f1 (n - 3)) (n := 0) hlen
          simpa [P13972390283796607779.f1] using h
        · have hlen : (1 : ℕ) < ([1, 1, 1, 3] : List ℕ).length := by
            show (1 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
            (fun n f1 => f1 (n - 3)) (n := 1) hlen
          simpa [P13972390283796607779.f1] using h
        · have hlen : (2 : ℕ) < ([1, 1, 1, 3] : List ℕ).length := by
            show (2 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
            (fun n f1 => f1 (n - 3)) (n := 2) hlen
          simpa [P13972390283796607779.f1] using h
        · have hlen : (3 : ℕ) < ([1, 1, 1, 3] : List ℕ).length := by
            show (3 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
            (fun n f1 => f1 (n - 3)) (n := 3) hlen
          simpa [P13972390283796607779.f1] using h
      · have hk4 : 4 ≤ k := by omega
        have hlen : ([1, 1, 1, 3] : List ℕ).length ≤ k := by
          show 4 ≤ k
          omega
        have hk3 : k - 3 < k := by omega
        have h2 : P13972390283796607779.f1 k =
            P13972390283796607779.f1 (k - 3) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 3]
            (fun n f1 => f1 (n - 3)) (n := k) hlen
          simpa [P13972390283796607779.f1, hk3] using h
        rw [h2, ih (k - 3) hk3]
        by_cases hc : k % 3 = 0 ∧ k ≠ 0
        · have hc3 : (k - 3) % 3 = 0 ∧ k - 3 ≠ 0 := by omega
          simp [hc, hc3]
        · have hc3 : ¬ ((k - 3) % 3 = 0 ∧ k - 3 ≠ 0) := by omega
          simp [hc, hc3]
  have hs : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), P13972390283796607779.f1 j =
      (m + 1) + 2 * (m / 3) := by
    intro m
    induction m with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      show (∑ j ∈ Finset.range (k + 1 + 1), P13972390283796607779.f1 j) =
        (k + 1 + 1) + 2 * ((k + 1) / 3)
      rw [Finset.sum_range_succ, ih]
      by_cases hd : (k + 1) % 3 = 0
      · have hf1 : P13972390283796607779.f1 (k + 1) = 3 := by
          simp [hf (k + 1), hd]
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [hf1, hdiv]
        omega
      · have hf1 : P13972390283796607779.f1 (k + 1) = 1 := by
          simp [hf (k + 1), hd]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [hf1, hdiv]
        omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have hnat1 : (n / 3) * 3 ≤ n := by omega
    have hnat2 : n < ((n / 3) + 1) * 3 := by omega
    have hq1 : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by
      exact_mod_cast hnat1
    have hq2 : (n : ℚ) < (((n / 3 : ℕ) : ℚ) + 1) * 3 := by
      exact_mod_cast hnat2
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      push_cast
      exact hq1
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      push_cast
      exact hq2
  have ha : P13972390283796607779.a n =
      ∑ j ∈ Finset.range (n + 1), P13972390283796607779.f1 j := by
    simp only [P13972390283796607779.a, SequenceMachineLib.memo_apply]
  rw [ha, hs n]
  simp only [A047223, A047223.P7534616584620956338.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  ring
