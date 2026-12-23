import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047360.P13812544933139971798.correct : A047360.P13812544933139971798.Spec := by
  have hf0 : A047360.P13812544933139971798.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5] (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [A047360.P13812544933139971798.f1] using h
  have hf1 : A047360.P13812544933139971798.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5] (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [A047360.P13812544933139971798.f1] using h
  have hf2 : A047360.P13812544933139971798.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5] (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [A047360.P13812544933139971798.f1] using h
  have hf3 : A047360.P13812544933139971798.f1 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5] (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [A047360.P13812544933139971798.f1] using h
  have hfstep : ∀ n, 4 ≤ n → A047360.P13812544933139971798.f1 n = A047360.P13812544933139971798.f1 (n - 3) := by
    intro n hn
    have hlen : ([1, 1, 1, 5] : List ℕ).length ≤ n := by
      show 4 ≤ n
      exact hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 5] (fun n f1 => f1 (n - 3)) (n := n) hlen
    simpa [A047360.P13812544933139971798.f1, show n - 3 < n by omega] using h
  have hf : ∀ n, A047360.P13812544933139971798.f1 n = if n = 0 then 1 else if n % 3 = 0 then 5 else 1 := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n < 4
    · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
    · have hge : 4 ≤ n := by omega
      rw [hfstep n hge, IH (n - 3) (by omega)]
      have hne1 : n ≠ 0 := by omega
      have hne2 : n - 3 ≠ 0 := by omega
      have hmod : (n - 3) % 3 = n % 3 := by omega
      simp [hne1, hne2, hmod]
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have h1 : 3 * (n / 3) ≤ n := by omega
      have h1' : (3 : ℚ) * (((n / 3 : ℕ) : ℤ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      push_cast at h1'
      linarith
    · have h2 : n < 3 * (n / 3 + 1) := by omega
      have h2' : (n : ℚ) < (3 : ℚ) * ((((n / 3 : ℕ) : ℤ) : ℚ) + 1) := by exact_mod_cast h2
      push_cast at h2'
      linarith
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), A047360.P13812544933139971798.f1 j = 4 * (n / 3) + (n + 1) := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ k IH =>
        rw [Finset.sum_range_succ, IH, hf (k + 1)]
        have hne : k + 1 ≠ 0 := by omega
        by_cases h : (k + 1) % 3 = 0
        · rw [if_neg hne, if_pos h]
          have hd : (k + 1) / 3 = k / 3 + 1 := by omega
          rw [hd]
          omega
        · rw [if_neg hne, if_neg h]
          have hd : (k + 1) / 3 = k / 3 := by omega
          rw [hd]
          omega
  intro n
  simp only [P13812544933139971798.a, A047360, A047360.P1163644791764173806.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hsum n, hfloor n]
  push_cast
  ring
