import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=2, a(1)=1, a(2)=1` -/
theorem A047202.P4024035153231276777.correct : A047202.P4024035153231276777.Spec := by
  intro n
  have hf0 : P4024035153231276777.f1 0 = 2 :=
    SequenceMachineLib.rec_of_lt ([2, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 0) (by decide)
  have hf1 : P4024035153231276777.f1 1 = 1 :=
    SequenceMachineLib.rec_of_lt ([2, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 1) (by decide)
  have hf2 : P4024035153231276777.f1 2 = 1 :=
    SequenceMachineLib.rec_of_lt ([2, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 2) (by decide)
  have hb0 : P12705462691346672858.a 0 = 2 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
  have hb1 : P12705462691346672858.a 1 = 3 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
  have hb2 : P12705462691346672858.a 2 = 4 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
  have hb3 : P12705462691346672858.a 3 = 7 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
  have hfstep : ∀ m : ℕ, 3 ≤ m →
      P4024035153231276777.f1 m = Nat.lor 1 (P4024035153231276777.f1 (m - 3)) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([2, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := m) (by simpa using hm)
    simp only [P4024035153231276777.f1]
    rw [h]
    simp [show m - 3 < m by omega]
  have hbstep : ∀ m : ℕ, 4 ≤ m →
      P12705462691346672858.a m =
        P12705462691346672858.a (m - 1) + P12705462691346672858.a (m - 3) -
          P12705462691346672858.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    simp only [P12705462691346672858.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega,
      show m - 4 < m by omega]
  have hf : ∀ m : ℕ, P4024035153231276777.f1 m =
      if m = 0 then 2 else if m % 3 = 0 then 3 else 1 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 3
    · interval_cases m <;> simp [hf0, hf1, hf2]
    · have hm3 : 3 ≤ m := by omega
      rw [hfstep m hm3, ih (m - 3) (by omega)]
      by_cases h0 : m - 3 = 0
      · have hm_eq : m = 3 := by omega
        subst hm_eq
        decide
      · by_cases hmod0 : m % 3 = 0
        · have hne : m ≠ 0 := by omega
          have hne3 : (m - 3) % 3 = 0 := by omega
          simp only [if_neg h0, if_pos hne3, if_neg hne, if_pos hmod0]
          decide
        · have hne : m ≠ 0 := by omega
          have hne3 : (m - 3) % 3 ≠ 0 := by omega
          simp only [if_neg h0, if_neg hne3, if_neg hne, if_neg hmod0]
          decide
  have ha : ∀ m : ℕ, P4024035153231276777.a m = 2 + m + 2 * (m / 3) := by
    intro m
    induction m with
    | zero =>
        simp [P4024035153231276777.a, hf0]
    | succ m ih =>
        have hsum : P4024035153231276777.a (m + 1) =
            P4024035153231276777.a m + P4024035153231276777.f1 (m + 1) := by
          simp only [P4024035153231276777.a, SequenceMachineLib.memo_apply]
          rw [Finset.sum_range_succ]
        rw [hsum, ih, hf (m + 1)]
        by_cases hmod : (m + 1) % 3 = 0
        · simp only [if_neg (show m + 1 ≠ 0 by omega), if_pos hmod]
          omega
        · simp only [if_neg (show m + 1 ≠ 0 by omega), if_neg hmod]
          omega
  have hb : ∀ m : ℕ, P12705462691346672858.a m =
      ((2 + m + 2 * (m / 3) : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
    · have hm4 : 4 ≤ m := by omega
      rw [hbstep m hm4, ih (m - 1) (by omega), ih (m - 3) (by omega),
        ih (m - 4) (by omega)]
      have hnat : (2 + (m - 1) + 2 * ((m - 1) / 3)) +
            (2 + (m - 3) + 2 * ((m - 3) / 3)) =
          (2 + (m - 4) + 2 * ((m - 4) / 3)) + (2 + m + 2 * (m / 3)) := by omega
      push_cast
      omega
  have key : (P4024035153231276777.a n : ℤ) = P12705462691346672858.a n := by
    rw [ha n, hb n]
  simp only [A047202, Nat.add_sub_cancel]
  exact key
