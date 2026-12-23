import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `4*floor(n/2)+n` -/
theorem A047225.P6465596776430316591.correct : A047225.P6465596776430316591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [P6465596776430316591.a, A047225, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    by_cases h0 : n = 0
    · subst h0
      have hr : P18263311134364995427.a 0 = 0 :=
        SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ) (fun n a => a (n - 2) + 6) (show (0 : ℕ) < ([0, 1] : List ℕ).length by norm_num)
      rw [hr]
      norm_num
    · by_cases h1 : n = 1
      · subst h1
        have hr : P18263311134364995427.a 1 = 1 :=
          SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ) (fun n a => a (n - 2) + 6) (show (1 : ℕ) < ([0, 1] : List ℕ).length by norm_num)
        rw [hr]
        norm_num
      · have h2 : 2 ≤ n := by omega
        have ih2 := ih (n - 2) (by omega)
        simp only [P6465596776430316591.a, A047225, SequenceMachineLib.memo_apply, Nat.add_sub_cancel] at ih2
        have hrgt : P18263311134364995427.a n = P18263311134364995427.a (n - 2) + 6 := by
          have hle : ([0, 1] : List ℕ).length ≤ n := h2
          have hrec := SequenceMachineLib.rec_of_le ([0, 1] : List ℕ) (fun n a => a (n - 2) + 6) hle
          dsimp only at hrec
          rw [if_pos (show n - 2 < n by omega)] at hrec
          exact hrec
        have hfloor : ⌊(n : ℚ) / 2⌋ = ⌊((n - 2 : ℕ) : ℚ) / 2⌋ + 1 := by
          have hc : (n : ℚ) = ((n - 2 : ℕ) : ℚ) + 2 := by
            rw [Nat.cast_sub h2]
            push_cast
            ring
          have hdiv : (n : ℚ) / 2 = ((n - 2 : ℕ) : ℚ) / 2 + 1 := by
            rw [hc]
            ring
          rw [hdiv, Int.floor_add_one]
        have hcastZ : (n : ℤ) = ((n - 2 : ℕ) : ℤ) + 2 := by
          rw [Nat.cast_sub h2]
          push_cast
          ring
        rw [hrgt]
        push_cast
        rw [hfloor, hcastZ]
        linear_combination ih2
