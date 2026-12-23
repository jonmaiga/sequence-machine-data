import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-4)+7` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5` -/
theorem A047392.P1060429774797559873.correct : A047392.P1060429774797559873.Spec := by
  intro n
  have hRHS : ∀ k : ℕ, A047392 (k + 1) = (k : ℤ) + ⌊(3 * (k : ℚ)) / 4⌋ := by
    intro k
    simp [A047392, A047392.P7919398381241261674.a]
  have ha0 : P1060429774797559873.a 0 = 0 := by
    simpa [P1060429774797559873.a] using
      @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 3, 5] : List ℕ)
        (fun (n : ℕ) (f : ℕ → ℕ) => f (n - 4) + 7) 0 (by norm_num)
  have ha1 : P1060429774797559873.a 1 = 1 := by
    simpa [P1060429774797559873.a] using
      @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 3, 5] : List ℕ)
        (fun (n : ℕ) (f : ℕ → ℕ) => f (n - 4) + 7) 1 (by norm_num)
  have ha2 : P1060429774797559873.a 2 = 3 := by
    simpa [P1060429774797559873.a] using
      @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 3, 5] : List ℕ)
        (fun (n : ℕ) (f : ℕ → ℕ) => f (n - 4) + 7) 2 (by norm_num)
  have ha3 : P1060429774797559873.a 3 = 5 := by
    simpa [P1060429774797559873.a] using
      @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 3, 5] : List ℕ)
        (fun (n : ℕ) (f : ℕ → ℕ) => f (n - 4) + 7) 3 (by norm_num)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [hRHS] <;> norm_num [ha0, ha1, ha2, ha3]
    · push_neg at hn
      have hlen : ([0, 1, 3, 5] : List ℕ).length ≤ n := by
        show 4 ≤ n
        omega
      have hrec : P1060429774797559873.a n = P1060429774797559873.a (n - 4) + 7 := by
        unfold P1060429774797559873.a
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [show n - 4 < n by omega]
      have hcast : ((P1060429774797559873.a n : ℕ) : ℤ) =
          ((P1060429774797559873.a (n - 4) : ℕ) : ℤ) + 7 := by
        simp [hrec]
      have ihm : ((P1060429774797559873.a (n - 4) : ℕ) : ℤ) =
          (((n - 4 : ℕ)) : ℤ) + ⌊(3 * (((n - 4 : ℕ)) : ℚ)) / 4⌋ := by
        have h := ih (n - 4) (by omega)
        rw [hRHS (n - 4)] at h
        exact h
      have hfloor : ⌊(3 * (n : ℚ)) / 4⌋ =
          ⌊(3 * (((n - 4 : ℕ)) : ℚ)) / 4⌋ + 3 := by
        have h1 : (3 * (n : ℚ)) / 4 =
            (3 * (((n - 4 : ℕ)) : ℚ)) / 4 + ((3 : ℤ) : ℚ) := by
          rw [Nat.cast_sub (show 4 ≤ n by omega)]
          push_cast
          ring
        rw [h1, Int.floor_add_intCast]
      have hsubZ : (((n - 4 : ℕ)) : ℤ) = (n : ℤ) - 4 := by
        rw [Nat.cast_sub (show 4 ≤ n by omega)]
        norm_num
      rw [hRHS n, hcast, ihm, hfloor, hsubZ]
      ring
