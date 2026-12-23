import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*n-2*floor(n/3)-n²%3` -/
theorem A047386.P6957117758500139965.correct : A047386.P6957117758500139965.Spec := by
  intro n
  have hmod : ∀ k : ℕ, (k + 3) ^ 2 % 3 = k ^ 2 % 3 := by
    intro k
    calc (k + 3) ^ 2 % 3 = ((k + 3) % 3) * ((k + 3) % 3) % 3 := by
          rw [pow_two]
          exact Nat.mul_mod _ _ _
      _ = (k % 3) * (k % 3) % 3 := by rw [Nat.add_mod_right]
      _ = k ^ 2 % 3 := by
          rw [pow_two]
          exact (Nat.mul_mod k k 3).symm
  have hfloor : ∀ k : ℕ, ⌊(((k + 3 : ℕ) : ℚ) / 3)⌋ = ⌊((k : ℚ) / 3)⌋ + 1 := by
    intro k
    have he : (((k + 3 : ℕ) : ℚ) / 3) = (k : ℚ) / 3 + 1 := by
      push_cast
      ring
    rw [he, Int.floor_add_one]
  have shift : ∀ k : ℕ, P6957117758500139965.a (k + 3) = P6957117758500139965.a k + 7 := by
    intro k
    simp only [P6957117758500139965.a, SequenceMachineLib.memo_apply]
    rw [hmod k, hfloor k]
    push_cast
    ring
  have hA : ∀ m : ℕ, A047386 (m + 1) = P2577178386288031813.a m := by
    intro m
    simp [A047386]
  have hs0 : P2577178386288031813.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7]
      (fun n f => f (n - 1) + f (n - 3) - f (n - 4)) (n := 0) (by decide)
    simpa [P2577178386288031813.a] using h
  have hs1 : P2577178386288031813.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7]
      (fun n f => f (n - 1) + f (n - 3) - f (n - 4)) (n := 1) (by decide)
    simpa [P2577178386288031813.a] using h
  have hs2 : P2577178386288031813.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7]
      (fun n f => f (n - 1) + f (n - 3) - f (n - 4)) (n := 2) (by decide)
    simpa [P2577178386288031813.a] using h
  have hs3 : P2577178386288031813.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7]
      (fun n f => f (n - 1) + f (n - 3) - f (n - 4)) (n := 3) (by decide)
    simpa [P2577178386288031813.a] using h
  have hf0 : P6957117758500139965.a 0 = 0 := by
    simp only [P6957117758500139965.a, SequenceMachineLib.memo_apply]
    norm_num
  have hf1 : P6957117758500139965.a 1 = 2 := by
    simp only [P6957117758500139965.a, SequenceMachineLib.memo_apply]
    norm_num
  have hf2 : P6957117758500139965.a 2 = 5 := by
    simp only [P6957117758500139965.a, SequenceMachineLib.memo_apply]
    norm_num
  have hf3 : P6957117758500139965.a 3 = 7 := by
    simp only [P6957117758500139965.a, SequenceMachineLib.memo_apply]
    norm_num
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · rw [hA 0, hs0, hf0]
      · rw [hA 1, hs1, hf1]
      · rw [hA 2, hs2, hf2]
      · rw [hA 3, hs3, hf3]
    · push_neg at hn
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
      have iht := ih t (by omega)
      have iht1 := ih (t + 1) (by omega)
      have iht3 := ih (t + 3) (by omega)
      rw [hA t] at iht
      rw [hA (t + 1)] at iht1
      rw [hA (t + 3)] at iht3
      have hstep : P2577178386288031813.a (t + 4) =
          P2577178386288031813.a (t + 3) + P2577178386288031813.a (t + 1) -
            P2577178386288031813.a t := by
        have hlen : ([(0 : ℤ), 2, 5, 7] : List ℤ).length ≤ t + 4 := by
          show 4 ≤ t + 4
          omega
        simp only [P2577178386288031813.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp only [show t + 4 - 1 = t + 3 by omega, show t + 4 - 3 = t + 1 by omega,
          show t + 4 - 4 = t by omega, if_pos (show t + 3 < t + 4 by omega),
          if_pos (show t + 1 < t + 4 by omega), if_pos (show t < t + 4 by omega)]
      have hF : P6957117758500139965.a (t + 4) =
          P6957117758500139965.a (t + 3) + P6957117758500139965.a (t + 1) -
            P6957117758500139965.a t := by
        have e4 : t + 4 = (t + 1) + 3 := by omega
        rw [e4, shift (t + 1), shift t]
        ring
      rw [hA (t + 4), hstep, ← iht3, ← iht1, ← iht]
      exact hF
