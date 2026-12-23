import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-5)+7` with `a(0)=0, a(1)=1, a(2)=3, a(3)=4, a(4)=5` -/
theorem A047367.P15386327562725390618.correct : A047367.P15386327562725390618.Spec := by
  unfold P15386327562725390618.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    have hRHS : ∀ m : ℕ, A047367 (m + 1) = ⌊(7 * (m : ℚ) + 1) / 5⌋ := by
      intro m
      simp [A047367, P229363764808022562.a]
    rw [hRHS n]
    by_cases hn : n < 5
    · have hlen : n < ([0, 1, 3, 4, 5] : List ℕ).length := by simpa using hn
      have hrec := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℕ) (fun n a => a (n - 5) + 7) hlen
      rw [show P15386327562725390618.a n = SequenceMachineLib.rec [0, 1, 3, 4, 5] (fun n a => a (n - 5) + 7) n from rfl, hrec]
      interval_cases n <;> simp <;> norm_num
    · have hn5 : 5 ≤ n := by omega
      have hrec : P15386327562725390618.a n = P15386327562725390618.a (n - 5) + 7 := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℕ) (fun n a => a (n - 5) + 7) (n := n) (by simpa using hn5)
        have hlt : n - 5 < n := by omega
        simpa [P15386327562725390618.a, hlt] using h
      have hIH := IH (n - 5) (by omega)
      rw [hRHS (n - 5)] at hIH
      rw [hrec]
      push_cast
      rw [hIH]
      have e : (7 * (n : ℚ) + 1) / 5 = (7 * ((n - 5 : ℕ) : ℚ) + 1) / 5 + ((7 : ℤ) : ℚ) := by
        rw [Nat.cast_sub hn5]
        push_cast
        ring
      rw [e]
      simp
