import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, a(n-3))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047349.P18409628838104427499.correct : A047349.P18409628838104427499.Spec := by
  intro n
  have hf0 : P18409628838104427499.f1 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 2, 2, 3] : List ℕ)
      (fun n g => Nat.lor 2 (g (n - 3))) (n := 0) (by decide)
  have hf1 : P18409628838104427499.f1 1 = 2 :=
    SequenceMachineLib.rec_of_lt ([0, 2, 2, 3] : List ℕ)
      (fun n g => Nat.lor 2 (g (n - 3))) (n := 1) (by decide)
  have hf2 : P18409628838104427499.f1 2 = 2 :=
    SequenceMachineLib.rec_of_lt ([0, 2, 2, 3] : List ℕ)
      (fun n g => Nat.lor 2 (g (n - 3))) (n := 2) (by decide)
  have hf3 : P18409628838104427499.f1 3 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 2, 2, 3] : List ℕ)
      (fun n g => Nat.lor 2 (g (n - 3))) (n := 3) (by decide)
  have hfstep : ∀ m : ℕ, 4 ≤ m →
      P18409628838104427499.f1 m = Nat.lor 2 (P18409628838104427499.f1 (m - 3)) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 2, 3] : List ℕ)
      (fun n g => Nat.lor 2 (g (n - 3))) (n := m) (by simpa using hm)
    simp only [P18409628838104427499.f1]
    rw [h]
    simp [show m - 3 < m by omega]
  have hf : ∀ m : ℕ, P18409628838104427499.f1 m =
      if m = 0 then 0 else if m % 3 = 0 then 3 else 2 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;> norm_num [hf0, hf1, hf2, hf3]
    · have hm4 : 4 ≤ m := by omega
      rw [hfstep m hm4, ih (m - 3) (by omega)]
      have hne0 : m - 3 ≠ 0 := by omega
      have hne : m ≠ 0 := by omega
      by_cases hmod0 : m % 3 = 0
      · have hne3 : (m - 3) % 3 = 0 := by omega
        simp only [hne0, hne3, hne, hmod0] <;> decide
      · have hne3 : (m - 3) % 3 ≠ 0 := by omega
        simp only [hne0, hne3, hne, hmod0] <;> decide
  have ha : ∀ m : ℕ, P18409628838104427499.a m = 2 * m + m / 3 := by
    intro m
    induction m with
    | zero =>
        simp [P18409628838104427499.a, hf0]
    | succ m ih =>
        have hsum : P18409628838104427499.a (m + 1) =
            P18409628838104427499.a m + P18409628838104427499.f1 (m + 1) := by
          simp only [P18409628838104427499.a, SequenceMachineLib.memo_apply]
          rw [Finset.sum_range_succ]
        rw [hsum, ih, hf (m + 1)]
        by_cases hmod : (m + 1) % 3 = 0
        · simp only [if_neg (show m + 1 ≠ 0 by omega), if_pos hmod]
          omega
        · simp only [if_neg (show m + 1 ≠ 0 by omega), if_neg hmod]
          omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have hdivmod : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      have h : 3 * (n / 3) + n % 3 = n := by omega
      exact_mod_cast h.symm
    have hmodlt : ((n % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt n (by norm_num)
    have hmodge : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  rw [ha n]
  show ((2 * n + n / 3 : ℕ) : ℤ) = ⌊(n : ℚ) / 3⌋ + 2 * (n : ℤ)
  rw [hfloor]
  push_cast
  ring
