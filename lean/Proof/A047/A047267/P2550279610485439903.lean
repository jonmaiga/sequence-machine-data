import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, dr(6*n))]` -/
theorem A047267.P2550279610485439903.correct : A047267.P2550279610485439903.Spec := by
  unfold P2550279610485439903.Spec
  have hf : ∀ m : ℕ, 1 ≤ m → P2550279610485439903.f1 m =
      if m % 3 = 0 then 1 else if m % 3 = 1 then 2 else 3 := by
    intro m hm
    have hne : (6 * (m : ℤ)) ≠ 0 := by omega
    have e : (6 * (m : ℤ)).natAbs = 6 * m := by omega
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · have h9 : (6 * m - 1) % 9 = 8 := by omega
      simp only [P2550279610485439903.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, e, h9, if_pos h]
      decide
    · have h9 : (6 * m - 1) % 9 = 5 := by omega
      simp only [P2550279610485439903.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, e, h9, if_neg (by omega : ¬ m % 3 = 0), if_pos h]
      decide
    · have h9 : (6 * m - 1) % 9 = 2 := by omega
      simp only [P2550279610485439903.f1, SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, e, h9, if_neg (by omega : ¬ m % 3 = 0), if_neg (by omega : ¬ m % 3 = 1)]
      decide
  have hf0 : P2550279610485439903.f1 0 = 0 := by decide
  have hf1 : P2550279610485439903.f1 1 = 2 := by
    rw [hf 1 (by omega)]
    decide
  have hf2 : P2550279610485439903.f1 2 = 3 := by
    rw [hf 2 (by omega)]
    decide
  have hf3 : P2550279610485439903.f1 3 = 1 := by
    rw [hf 3 (by omega)]
    decide
  have hsum : ∀ m : ℕ, 1 ≤ m → P2550279610485439903.a m =
      P2550279610485439903.a (m - 1) + P2550279610485439903.f1 m := by
    intro m hm
    simp only [P2550279610485439903.a, SequenceMachineLib.memo_apply]
    rw [show m - 1 + 1 = m by omega, Finset.sum_range_succ]
  have ha0 : P2550279610485439903.a 0 = 0 := by
    simp [P2550279610485439903.a, hf0]
  have ha1 : P2550279610485439903.a 1 = 2 := by
    have h := hsum 1 (by omega)
    rw [show (1 : ℕ) - 1 = 0 by omega, ha0, hf1] at h
    omega
  have ha2 : P2550279610485439903.a 2 = 5 := by
    have h := hsum 2 (by omega)
    rw [show (2 : ℕ) - 1 = 1 by omega, ha1, hf2] at h
    omega
  have ha3 : P2550279610485439903.a 3 = 6 := by
    have h := hsum 3 (by omega)
    rw [show (3 : ℕ) - 1 = 2 by omega, ha2, hf3] at h
    omega
  have hb0 : A047267.P9445888636316524669.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (n := 0) [(0 : ℤ), 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hb1 : A047267.P9445888636316524669.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (n := 1) [(0 : ℤ), 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hb2 : A047267.P9445888636316524669.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (n := 2) [(0 : ℤ), 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hb3 : A047267.P9445888636316524669.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (n := 3) [(0 : ℤ), 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hB : ∀ n : ℕ, 4 ≤ n → A047267.P9445888636316524669.a n =
      A047267.P9445888636316524669.a (n - 1) +
        A047267.P9445888636316524669.a (n - 3) -
        A047267.P9445888636316524669.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (n := n) [(0 : ℤ), 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn)
    have c1 : n - 1 < n := by omega
    have c2 : n - 3 < n := by omega
    have c3 : n - 4 < n := by omega
    simpa [A047267.P9445888636316524669.a, c1, c2, c3] using h
  have key : ∀ n : ℕ, (P2550279610485439903.a n : ℤ) =
      A047267.P9445888636316524669.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · simp [ha0, hb0]
      · simp [ha1, hb1]
      · simp [ha2, hb2]
      · simp [ha3, hb3]
    · have hn4 : 4 ≤ n := by omega
      rw [hB n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
        ← ih (n - 4) (by omega)]
      have e1 := hsum n (by omega)
      have e2 := hsum (n - 3) (by omega)
      rw [show n - 3 - 1 = n - 4 by omega] at e2
      have ef : P2550279610485439903.f1 n = P2550279610485439903.f1 (n - 3) := by
        rw [hf n (by omega), hf (n - 3) (by omega),
          show n % 3 = (n - 3) % 3 by omega]
      have e1z : (P2550279610485439903.a n : ℤ) =
          (P2550279610485439903.a (n - 1) : ℤ) +
            (P2550279610485439903.f1 n : ℤ) := by
        exact_mod_cast e1
      have e2z : (P2550279610485439903.a (n - 3) : ℤ) =
          (P2550279610485439903.a (n - 4) : ℤ) +
            (P2550279610485439903.f1 (n - 3) : ℤ) := by
        exact_mod_cast e2
      have efz : (P2550279610485439903.f1 n : ℤ) =
          (P2550279610485439903.f1 (n - 3) : ℤ) := by
        exact_mod_cast ef
      omega
  intro n
  unfold A047267
  rw [show n + 1 - 1 = n by omega]
  exact key n
