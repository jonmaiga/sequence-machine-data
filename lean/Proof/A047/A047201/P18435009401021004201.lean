import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047201.P18435009401021004201.correct : A047201.P18435009401021004201.Spec := by
  unfold P18435009401021004201.Spec
  have hf0 : P18435009401021004201.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (0 : ℕ) < ([1, 1, 1, 1, 2] : List ℕ).length by decide)
    exact h
  have hf1 : P18435009401021004201.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (1 : ℕ) < ([1, 1, 1, 1, 2] : List ℕ).length by decide)
    exact h
  have hf2 : P18435009401021004201.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (2 : ℕ) < ([1, 1, 1, 1, 2] : List ℕ).length by decide)
    exact h
  have hf3 : P18435009401021004201.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (3 : ℕ) < ([1, 1, 1, 1, 2] : List ℕ).length by decide)
    exact h
  have hf4 : P18435009401021004201.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (4 : ℕ) < ([1, 1, 1, 1, 2] : List ℕ).length by decide)
    exact h
  have hf_step : ∀ n : ℕ, 5 ≤ n → P18435009401021004201.f1 n = P18435009401021004201.f1 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 1, 1, 1, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show ([1, 1, 1, 1, 2] : List ℕ).length ≤ n by simpa using hn)
    simp [show n - 4 < n by omega] at h
    exact h
  have hf_formula : ∀ n : ℕ, P18435009401021004201.f1 n = if n = 0 then 1 else if n % 4 = 0 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n < 5
    · interval_cases n <;> simp [hf0, hf1, hf2, hf3, hf4]
    · have hn5 : 5 ≤ n := by omega
      have hmod : (n - 4) % 4 = n % 4 := by omega
      rw [hf_step n hn5, IH (n - 4) (by omega), if_neg (show n - 4 ≠ 0 by omega), if_neg (show n ≠ 0 by omega), hmod]
  have ha_nat : ∀ n : ℕ, 1 ≤ n → P18435009401021004201.a n = P18435009401021004201.a (n - 1) + P18435009401021004201.f1 n := by
    intro n hn
    unfold P18435009401021004201.a
    simp only [SequenceMachineLib.memo_apply]
    rw [show n - 1 + 1 = n by omega, Finset.sum_range_succ]
  have ha0 : P18435009401021004201.a 0 = 1 := by
    unfold P18435009401021004201.a
    simp [hf0]
  have hfloor : ∀ n : ℕ, ⌊((n : ℚ) + 4) / 4⌋ = (((n + 4) / 4 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    have h1 : 4 * ((n + 4) / 4) ≤ n + 4 := by omega
    have h2 : n + 4 < 4 * (((n + 4) / 4) + 1) := by omega
    have h1q : (4 : ℚ) * (((n + 4) / 4 : ℕ) : ℚ) ≤ (n : ℚ) + 4 := by exact_mod_cast h1
    have h2q : (n : ℚ) + 4 < 4 * ((((n + 4) / 4 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
    constructor
    · have h' : (((n + 4) / 4 : ℕ) : ℚ) ≤ ((n : ℚ) + 4) / 4 := by linarith
      exact_mod_cast h'
    · have h' : ((n : ℚ) + 4) / 4 < (((n + 4) / 4 : ℕ) : ℚ) + 1 := by linarith
      exact_mod_cast h'
  have hb : ∀ n : ℕ, P7922111329250007855.a n = (n : ℤ) + (((n + 4) / 4 : ℕ) : ℤ) := by
    intro n
    unfold P7922111329250007855.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hfloor n]
  have key : ∀ n : ℕ, (P18435009401021004201.a n : ℤ) = (n : ℤ) + (((n + 4) / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n IH =>
      by_cases hm : (n + 1) % 4 = 0
      · have hfv : P18435009401021004201.f1 (n + 1) = 2 := by
          rw [hf_formula (n + 1), if_neg (show n + 1 ≠ 0 by omega), if_pos hm]
        have hstepz : (P18435009401021004201.a (n + 1) : ℤ) = (P18435009401021004201.a n : ℤ) + 2 := by
          have h := ha_nat (n + 1) (by omega)
          rw [show n + 1 - 1 = n by omega, hfv] at h
          exact_mod_cast h
        have hdiv : ((n + 1 + 4) / 4 : ℕ) = ((n + 4) / 4) + 1 := by omega
        rw [hstepz, IH, hdiv]
        push_cast
        ring
      · have hfv : P18435009401021004201.f1 (n + 1) = 1 := by
          rw [hf_formula (n + 1), if_neg (show n + 1 ≠ 0 by omega), if_neg hm]
        have hstepz : (P18435009401021004201.a (n + 1) : ℤ) = (P18435009401021004201.a n : ℤ) + 1 := by
          have h := ha_nat (n + 1) (by omega)
          rw [show n + 1 - 1 = n by omega, hfv] at h
          exact_mod_cast h
        have hdiv : ((n + 1 + 4) / 4 : ℕ) = ((n + 4) / 4) := by omega
        rw [hstepz, IH, hdiv]
        push_cast
        ring
  intro n
  simpa [A047201, hb n] using key n
