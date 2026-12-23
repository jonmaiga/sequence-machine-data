import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047361.P18371875522030960904.correct : A047361.P18371875522030960904.Spec := by
  unfold P18371875522030960904.Spec
  have hs0 : P18371875522030960904.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (0 : ℕ) < ([0, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hs1 : P18371875522030960904.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (1 : ℕ) < ([0, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hs2 : P18371875522030960904.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (2 : ℕ) < ([0, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hs3 : P18371875522030960904.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (3 : ℕ) < ([0, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hs4 : P18371875522030960904.f1 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (4 : ℕ) < ([0, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hf : ∀ n : ℕ, P18371875522030960904.f1 n = if n = 0 then 0 else if n % 4 = 0 then 4 else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;> simp [hs0, hs1, hs2, hs3, hs4]
    · have hle : ([0, 1, 1, 1, 4] : List ℕ).length ≤ n := by
        show 5 ≤ n
        omega
      have hstep : P18371875522030960904.f1 n = P18371875522030960904.f1 (n - 4) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) hle
        simp [show n - 4 < n by omega] at h
        exact h
      rw [hstep, ih (n - 4) (by omega)]
      have hmod : (n - 4) % 4 = n % 4 := by omega
      have hne1 : ¬ (n - 4 = 0) := by omega
      have hne2 : ¬ (n = 0) := by omega
      rw [hmod]
      simp [hne1, hne2]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P18371875522030960904.f1 j) = n + 3 * (n / 4) := by
    intro n
    induction n with
    | zero => simp [hs0]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hmod : (n + 1) % 4 = 0
        · have hd : (n + 1) / 4 = n / 4 + 1 := by omega
          have hf1 : P18371875522030960904.f1 (n + 1) = 4 := by
            rw [hf (n + 1)]
            simp [show ¬ (n + 1 = 0) by omega, hmod]
          rw [hf1, hd]
          omega
        · have hd : (n + 1) / 4 = n / 4 := by omega
          have hf1 : P18371875522030960904.f1 (n + 1) = 1 := by
            rw [hf (n + 1)]
            simp [show ¬ (n + 1 = 0) by omega, hmod]
          rw [hf1, hd]
          omega
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have hnat : 4 * (n / 4) ≤ n := by omega
      have hcast : ((4 * (n / 4) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    · have hnat : n < 4 * (n / 4 + 1) := by omega
      have hcast : (n : ℚ) < ((4 * (n / 4 + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
  intro n
  have ha : P18371875522030960904.a n = ∑ j ∈ Finset.range (n + 1), P18371875522030960904.f1 j := by
    simp [P18371875522030960904.a]
  rw [ha, hsum n]
  simp only [A047361, A047361.P13751878751282116356.a, SequenceMachineLib.memo_apply, show n + 1 - 1 = n by omega]
  rw [hfloor n]
  push_cast
  ring
