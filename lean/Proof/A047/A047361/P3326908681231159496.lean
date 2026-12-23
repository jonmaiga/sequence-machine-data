import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-4)+7` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047361.P3326908681231159496.correct : A047361.P3326908681231159496.Spec := by
  unfold P3326908681231159496.Spec
  have ha0 : P3326908681231159496.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (n := 0) (by norm_num)
    exact h
  have ha1 : P3326908681231159496.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (n := 1) (by norm_num)
    exact h
  have ha2 : P3326908681231159496.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (n := 2) (by norm_num)
    exact h
  have ha3 : P3326908681231159496.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (n := 3) (by norm_num)
    exact h
  have key : ∀ n, (P3326908681231159496.a n : ℤ) = (n : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · have hf0 : ⌊(n : ℚ) / 4⌋ = 0 := by
          rw [Int.floor_eq_iff]
          have hnQ : (n : ℚ) < 4 := by exact_mod_cast hn
          have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
          refine ⟨?_, ?_⟩ <;> simp only [Int.cast_zero, zero_add] <;> linarith
        rw [hf0]
        interval_cases n <;> simp only [ha0, ha1, ha2, ha3, Nat.cast_zero, Nat.cast_ofNat, mul_zero, add_zero]
      · have hn4 : 4 ≤ n := by omega
        have ha : P3326908681231159496.a n = P3326908681231159496.a (n - 4) + 7 := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (n := n) hn4
          have hlt : n - 4 < n := by omega
          simp [hlt] at h
          exact h
        have hcastZ : (((n - 4 : ℕ)) : ℤ) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub hn4, Nat.cast_ofNat]
        have hcastQ : (((n - 4 : ℕ)) : ℚ) = (n : ℚ) - 4 := by
          rw [Nat.cast_sub hn4, Nat.cast_ofNat]
        have hf : ⌊(((n - 4 : ℕ)) : ℚ) / 4⌋ = ⌊(n : ℚ) / 4⌋ - 1 := by
          rw [hcastQ]
          have h2 : ((n : ℚ) - 4) / 4 = (n : ℚ) / 4 - 1 := by ring
          rw [h2, Int.floor_sub_one]
        have ih' := ih (n - 4) (by omega)
        rw [ha]
        push_cast
        rw [ih', hcastZ, hf]
        ring
  intro n
  rw [key n]
  simp [A047361, A047361.P13751878751282116356.a]
