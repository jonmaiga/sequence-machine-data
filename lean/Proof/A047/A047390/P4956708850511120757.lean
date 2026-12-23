import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=2` -/
theorem A047390.P4956708850511120757.correct : A047390.P4956708850511120757.Spec := by
  intro n
  have hf : ∀ k : ℕ, P4956708850511120757.f1 k =
      if k = 0 then 0 else if k % 3 = 1 then 3 else 2 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k
      · have hlen : (0 : ℕ) < ([0, 3, 2, 2] : List ℕ).length := by
          show (0 : ℕ) < 4
          omega
        have hrec := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 2, 2]
          (fun n f1 => f1 (n - 3)) (n := 0) hlen
        simpa [P4956708850511120757.f1] using hrec
      · have hlen : (1 : ℕ) < ([0, 3, 2, 2] : List ℕ).length := by
          show (1 : ℕ) < 4
          omega
        have hrec := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 2, 2]
          (fun n f1 => f1 (n - 3)) (n := 1) hlen
        simpa [P4956708850511120757.f1] using hrec
      · have hlen : (2 : ℕ) < ([0, 3, 2, 2] : List ℕ).length := by
          show (2 : ℕ) < 4
          omega
        have hrec := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 2, 2]
          (fun n f1 => f1 (n - 3)) (n := 2) hlen
        simpa [P4956708850511120757.f1] using hrec
      · have hlen : (3 : ℕ) < ([0, 3, 2, 2] : List ℕ).length := by
          show (3 : ℕ) < 4
          omega
        have hrec := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 2, 2]
          (fun n f1 => f1 (n - 3)) (n := 3) hlen
        simpa [P4956708850511120757.f1] using hrec
    · have hge : 4 ≤ k := by omega
      have h2 : P4956708850511120757.f1 k = P4956708850511120757.f1 (k - 3) := by
        have hlen : ([0, 3, 2, 2] : List ℕ).length ≤ k := by
          show (4 : ℕ) ≤ k
          omega
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 3, 2, 2]
          (fun n f1 => f1 (n - 3)) (n := k) hlen
        have hlt : k - 3 < k := by omega
        simpa [P4956708850511120757.f1, hlt] using h
      rw [h2, ih (k - 3) (by omega)]
      have hk0 : k ≠ 0 := by omega
      have hk30 : k - 3 ≠ 0 := by omega
      have hmod : (k - 3) % 3 = k % 3 := by omega
      simp [hk0, hk30, hmod]
  have hs : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P4956708850511120757.f1 j =
      2 * n + (n + 2) / 3 := by
    intro n
    induction n with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      have hk1 : k + 1 ≠ 0 := by omega
      by_cases hm : (k + 1) % 3 = 1
      · rw [if_neg hk1, if_pos hm]
        omega
      · rw [if_neg hk1, if_neg hm]
        omega
  have ha : P4956708850511120757.a n =
      ∑ j ∈ Finset.range (n + 1), P4956708850511120757.f1 j := by
    simp only [P4956708850511120757.a, SequenceMachineLib.memo_apply]
  have hceil : ⌈(n : ℚ) / 3⌉ = (((n + 2) / 3 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      have hnat1 : 3 * ((n + 2) / 3) ≤ n + 2 := by omega
      have hq1 : (3 : ℚ) * (((n + 2) / 3 : ℕ) : ℚ) ≤ (n : ℚ) + 2 := by
        exact_mod_cast hnat1
      linarith
    · simp only [Int.cast_natCast]
      have hnat2 : n ≤ 3 * ((n + 2) / 3) := by omega
      have hq2 : (n : ℚ) ≤ (3 : ℚ) * (((n + 2) / 3 : ℕ) : ℚ) := by
        exact_mod_cast hnat2
      linarith
  have hb : A047390 (n + 1) =
      (2 * (n : ℤ)) + (((n + 2) / 3 : ℕ) : ℤ) := by
    have hb0 : A047390 (n + 1) =
        (2 * (n : ℤ)) + ⌈(n : ℚ) / 3⌉ := by
      simp [A047390, A047390.P16633236360033250436.a]
    rw [hb0, hceil]
  rw [ha, hs n, hb]
  push_cast <;> ring
