import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7-floor(-a(n-2))` with `a(0)=0, a(1)=4` -/
theorem A047345.P17528976199041598570.correct : A047345.P17528976199041598570.Spec := by
  intro n
  have hRHS : ∀ k : ℕ, A047345 (k + 1) = ⌈(7 * (k : ℚ)) / 2⌉ := by
    intro k
    simp [A047345, A047345.P6949138983340683766.a]
  have ha0 : P17528976199041598570.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℤ)
      (fun n a => 7 - (-a (n - 2))) (show (0 : ℕ) < ([0, 4] : List ℤ).length by decide)
    simpa [P17528976199041598570.a] using h
  have ha1 : P17528976199041598570.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℤ)
      (fun n a => 7 - (-a (n - 2))) (show (1 : ℕ) < ([0, 4] : List ℤ).length by decide)
    simpa [P17528976199041598570.a] using h
  have hstep : ∀ k : ℕ, 2 ≤ k →
      P17528976199041598570.a k = 7 + P17528976199041598570.a (k - 2) := by
    intro k hk
    have hlen : ([0, 4] : List ℤ).length ≤ k := by simpa using hk
    have h := SequenceMachineLib.rec_of_le ([0, 4] : List ℤ)
      (fun n a => 7 - (-a (n - 2))) hlen
    have hlt : k - 2 < k := by omega
    simpa [P17528976199041598570.a, hlt] using h
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 2
    · interval_cases n
      · rw [ha0, hRHS 0]
        norm_num
      · rw [ha1, hRHS 1]
        first
        | norm_num
        | decide
    · have h2 : 2 ≤ n := by omega
      rw [hstep n h2, IH (n - 2) (by omega), hRHS (n - 2), hRHS n]
      have hcast : (((n - 2 : ℕ) : ℚ)) = (n : ℚ) - 2 := by
        simp [Nat.cast_sub h2]
      have heq : (7 * (n : ℚ)) / 2 =
          (7 * (((n - 2 : ℕ) : ℚ))) / 2 + ((7 : ℤ) : ℚ) := by
        rw [hcast]
        push_cast
        ring
      rw [heq]
      first
      | simp; ring
      | rw [ceil_add_intCast]; ring
      | rw [Int.ceil_add_intCast]; ring
