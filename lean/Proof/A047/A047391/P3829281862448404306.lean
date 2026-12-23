import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047391.P3829281862448404306.correct : A047391.P3829281862448404306.Spec := by
  unfold P3829281862448404306.Spec
  have hf0 : P3829281862448404306.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (0 : ℕ) < ([1, 2, 2, 3] : List ℕ).length by decide)
    exact h
  have hf1 : P3829281862448404306.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (1 : ℕ) < ([1, 2, 2, 3] : List ℕ).length by decide)
    exact h
  have hf2 : P3829281862448404306.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (2 : ℕ) < ([1, 2, 2, 3] : List ℕ).length by decide)
    exact h
  have hf3 : P3829281862448404306.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (3 : ℕ) < ([1, 2, 2, 3] : List ℕ).length by decide)
    exact h
  have hf : ∀ n : ℕ, P3829281862448404306.f1 n = if n = 0 then 1 else if n % 3 = 0 then 3 else 2 := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    by_cases hn : n < 4
    · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
    · have hlen : ([1, 2, 2, 3] : List ℕ).length ≤ n := by
        have hn4 : 4 ≤ n := by omega
        simpa using hn4
      have hstep : P3829281862448404306.f1 n = P3829281862448404306.f1 (n - 3) := by
        have h := SequenceMachineLib.rec_of_le ([1, 2, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) hlen
        simp [show n - 3 < n by omega] at h
        exact h
      rw [hstep, ih (n - 3) (by omega)]
      simp [show n ≠ 0 by omega, show n - 3 ≠ 0 by omega, show (n - 3) % 3 = n % 3 by omega]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P3829281862448404306.f1 j) = 2 * n + 1 + n / 3 := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_one, hf0]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, hf (n + 1)]
        have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
          have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
          omega
        rcases hcases with hc | hc | hc
        · have h1 : (n + 1) % 3 = 1 := by omega
          have h2 : (n + 1) / 3 = n / 3 := by omega
          rw [if_neg (show ¬ (n + 1 = 0) by omega), if_neg (show ¬ ((n + 1) % 3 = 0) by omega), h2]
          ring
        · have h1 : (n + 1) % 3 = 2 := by omega
          have h2 : (n + 1) / 3 = n / 3 := by omega
          rw [if_neg (show ¬ (n + 1 = 0) by omega), if_neg (show ¬ ((n + 1) % 3 = 0) by omega), h2]
          ring
        · have h1 : (n + 1) % 3 = 0 := by omega
          have h2 : (n + 1) / 3 = n / 3 + 1 := by omega
          rw [if_neg (show ¬ (n + 1 = 0) by omega), if_pos h1, h2]
          ring
  have hfloor : ∀ n : ℕ, ⌊((4 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋ = (n : ℤ) + 1 + (n : ℤ) / 3 := by
    intro n
    rw [Int.floor_eq_iff]
    have h1 : 3 * ((n : ℤ) / 3) ≤ (n : ℤ) := by omega
    have h2 : (n : ℤ) < 3 * ((n : ℤ) / 3) + 3 := by omega
    have h1q : (3 : ℚ) * (((n : ℤ) / 3 : ℤ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
    have h2q : (n : ℚ) < (3 : ℚ) * (((n : ℤ) / 3 : ℤ) : ℚ) + 3 := by exact_mod_cast h2
    constructor <;> push_cast <;> linarith
  intro n
  have ha : P3829281862448404306.a n = ∑ j ∈ Finset.range (n + 1), P3829281862448404306.f1 j := by
    simp [P3829281862448404306.a]
  rw [ha, hsum n]
  simp only [A047391, A047391.P4342711291905320168.a, SequenceMachineLib.memo_apply, show n + 1 - 1 = n by omega]
  rw [hfloor n]
  push_cast <;> ring
