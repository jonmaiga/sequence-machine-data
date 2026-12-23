import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=7` -/
theorem A047349.P13156025893642238615.correct : A047349.P13156025893642238615.Spec := by
  show ∀ n, P13156025893642238615.a n = A047349 (n + 1)
  have hA : ∀ k : ℕ, A047349 (k + 1) = ⌊(k : ℚ) / 3⌋ + (2 * (k : ℤ)) := by
    intro k
    simp [A047349, A047349.P15323562708383283295.a]
  have ha0 : P13156025893642238615.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P13156025893642238615.a] using h
  have ha1 : P13156025893642238615.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P13156025893642238615.a] using h
  have ha2 : P13156025893642238615.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P13156025893642238615.a] using h
  have ha3 : P13156025893642238615.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P13156025893642238615.a] using h
  have key : ∀ n, (∀ m < n, P13156025893642238615.a m = A047349 (m + 1)) →
      P13156025893642238615.a n = A047349 (n + 1) := by
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · rw [ha0, hA 0]; norm_num
      · rw [ha1, hA 1]; norm_num
      · rw [ha2, hA 2]; norm_num
      · rw [ha3, hA 3]; norm_num
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hrec : P13156025893642238615.a (m + 4) =
          P13156025893642238615.a (m + 3) + P13156025893642238615.a (m + 1) -
          P13156025893642238615.a m := by
        have hle : ([0, 2, 4, 7] : List ℤ).length ≤ m + 4 := by
          have hlen : ([0, 2, 4, 7] : List ℤ).length = 4 := rfl
          rw [hlen]
          omega
        have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) hle
        simpa [P13156025893642238615.a,
          (show m + 4 - 1 = m + 3 by omega),
          (show m + 4 - 3 = m + 1 by omega),
          (show m + 4 - 4 = m by omega),
          (show m + 3 < m + 4 by omega),
          (show m + 1 < m + 4 by omega),
          (show m < m + 4 by omega)] using h
      rw [hrec, ih (m + 3) (by omega), ih (m + 1) (by omega), ih m (by omega),
        hA (m + 3), hA (m + 1), hA m, hA (m + 4)]
      have hf1 : ⌊(((m + 4 : ℕ) : ℚ) / 3)⌋ = ⌊(((m + 1 : ℕ) : ℚ) / 3)⌋ + 1 := by
        have harg : (((m + 4 : ℕ) : ℚ) / 3) = (((m + 1 : ℕ) : ℚ) / 3) + 1 := by
          simp only [Nat.cast_add, Nat.cast_ofNat]
          ring
        rw [harg, Int.floor_add_one]
      have hf2 : ⌊(((m + 3 : ℕ) : ℚ) / 3)⌋ = ⌊((m : ℚ) / 3)⌋ + 1 := by
        have harg : (((m + 3 : ℕ) : ℚ) / 3) = ((m : ℚ) / 3) + 1 := by
          simp only [Nat.cast_add, Nat.cast_ofNat]
          ring
        rw [harg, Int.floor_add_one]
      rw [hf1, hf2]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring
  intro n
  exact Nat.strong_induction_on n key
