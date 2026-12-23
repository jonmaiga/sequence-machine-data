import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, dr(3*n))]` -/
theorem A047271.P605536137854164582.correct : A047271.P605536137854164582.Spec := by
  unfold P605536137854164582.Spec
  have hf0 : P605536137854164582.f1 0 = 0 := by decide
  have hf : ∀ m : ℕ, 1 ≤ m → P605536137854164582.f1 m =
      if m % 3 = 0 then 1 else if m % 3 = 1 then 3 else 2 := by
    intro m hm
    have hne : (3 * (m : ℤ)) ≠ 0 := by omega
    have e : (3 * (m : ℤ)).natAbs = 3 * m := by omega
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · have h9 : (3 * m - 1) % 9 = 8 := by omega
      simp only [P605536137854164582.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, e, h9, if_pos h]
      decide
    · have h9 : (3 * m - 1) % 9 = 2 := by omega
      simp only [P605536137854164582.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, e, h9, if_neg (show ¬ m % 3 = 0 by omega), if_pos h]
      decide
    · have h9 : (3 * m - 1) % 9 = 5 := by omega
      simp only [P605536137854164582.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, e, h9, if_neg (show ¬ m % 3 = 0 by omega),
        if_neg (show ¬ m % 3 = 1 by omega)]
      decide
  have hsum : ∀ m : ℕ, 1 ≤ m → P605536137854164582.a m =
      P605536137854164582.a (m - 1) + P605536137854164582.f1 m := by
    intro m hm
    simp only [P605536137854164582.a, SequenceMachineLib.memo_apply]
    rw [show m - 1 + 1 = m by omega, Finset.sum_range_succ]
  have hper : ∀ n : ℕ, 4 ≤ n → P605536137854164582.f1 n =
      P605536137854164582.f1 (n - 3) := by
    intro n hn
    rw [hf n (by omega), hf (n - 3) (by omega), show (n - 3) % 3 = n % 3 by omega]
  have hclosed : ∀ n : ℕ, P605536137854164582.a n =
      2 * n + (if n % 3 = 0 then 0 else 1) := by
    intro n
    induction n with
    | zero => simp [P605536137854164582.a, hf0]
    | succ n ih =>
      have hstep := hsum (n + 1) (by omega)
      rw [show n + 1 - 1 = n by omega] at hstep
      rw [hstep, ih, hf (n + 1) (by omega)]
      rcases (by omega : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2) with h | h | h
      · have hnmod : n % 3 = 2 := by omega
        simp only [if_pos h, if_neg (show ¬ n % 3 = 0 by omega)]
        omega
      · have hnmod : n % 3 = 0 := by omega
        simp only [if_neg (show ¬ (n + 1) % 3 = 0 by omega), if_pos h, if_pos hnmod]
        omega
      · have hnmod : n % 3 = 1 := by omega
        simp only [if_neg (show ¬ (n + 1) % 3 = 0 by omega),
          if_neg (show ¬ (n + 1) % 3 = 1 by omega), if_neg (show ¬ n % 3 = 0 by omega)]
        omega
  have hB0 : A047271.P4758711387469422698.a 0 = 0 := by
    simp only [A047271.P4758711387469422698.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hB1 : A047271.P4758711387469422698.a 1 = 3 := by
    simp only [A047271.P4758711387469422698.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hB2 : A047271.P4758711387469422698.a 2 = 5 := by
    simp only [A047271.P4758711387469422698.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hB3 : A047271.P4758711387469422698.a 3 = 6 := by
    simp only [A047271.P4758711387469422698.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hBrec : ∀ n : ℕ, 4 ≤ n → A047271.P4758711387469422698.a n =
      A047271.P4758711387469422698.a (n - 1) + A047271.P4758711387469422698.a (n - 3) -
        A047271.P4758711387469422698.a (n - 4) := by
    intro n hn
    have hlt1 : n - 1 < n := by omega
    have hlt3 : n - 3 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have hlen : ([0, 3, 5, 6] : List ℤ).length ≤ n := by
      rw [show ([0, 3, 5, 6] : List ℤ).length = 4 from rfl]
      exact hn
    unfold A047271.P4758711387469422698.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos hlt1, if_pos hlt3, if_pos hlt4]
  have hmain : ∀ n : ℕ, (P605536137854164582.a n : ℤ) =
      A047271.P4758711387469422698.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hnlt : n < 4
      · interval_cases n <;> simp [hclosed, hB0, hB1, hB2, hB3]
      · have hn : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hcastn : (P605536137854164582.a n : ℤ) =
            (P605536137854164582.a (n - 1) : ℤ) + (P605536137854164582.f1 n : ℤ) := by
          exact_mod_cast hsum n (by omega)
        have hcastn3 : (P605536137854164582.a (n - 3) : ℤ) =
            (P605536137854164582.a (n - 4) : ℤ) + (P605536137854164582.f1 (n - 3) : ℤ) := by
          have hs := hsum (n - 3) (by omega)
          rw [show n - 3 - 1 = n - 4 by omega] at hs
          exact_mod_cast hs
        rw [hBrec n hn, ← ih1, ← ih3, ← ih4, hcastn, hcastn3, hper n hn]
        ring
  intro n
  simpa [A047271] using hmain n
