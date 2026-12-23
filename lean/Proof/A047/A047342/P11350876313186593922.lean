import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3/(4-a(n-3))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047342.P11350876313186593922.correct : A047342.P11350876313186593922.Spec := by
  have hf0 : P11350876313186593922.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 0) (by simp)
    simpa [P11350876313186593922.f1] using h
  have hf1 : P11350876313186593922.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 1) (by simp)
    simpa [P11350876313186593922.f1] using h
  have hf2 : P11350876313186593922.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 2) (by simp)
    simpa [P11350876313186593922.f1] using h
  have hf3 : P11350876313186593922.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 3) (by simp)
    simpa [P11350876313186593922.f1] using h
  have hb0 : P2366620083164869497.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [P2366620083164869497.a] using h
  have hb1 : P2366620083164869497.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [P2366620083164869497.a] using h
  have hb2 : P2366620083164869497.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [P2366620083164869497.a] using h
  have hb3 : P2366620083164869497.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [P2366620083164869497.a] using h
  have hf_rec : ∀ n : ℕ, 4 ≤ n → P11350876313186593922.f1 n = 3 / (4 - P11350876313186593922.f1 (n - 3)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℚ) [0, 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P11350876313186593922.f1, show n - 3 < n by omega] using h
  have hb_rec : ∀ n : ℕ, 4 ≤ n → P2366620083164869497.a n = P2366620083164869497.a (n - 1) + P2366620083164869497.a (n - 3) - P2366620083164869497.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [P2366620083164869497.a, show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using h
  have hF_val : ∀ n : ℕ, 1 ≤ n → P11350876313186593922.f1 n = 1 ∨ P11350876313186593922.f1 n = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn
      by_cases hlt : n < 4
      · interval_cases n <;> norm_num [hf1, hf2, hf3]
      · have hn4 : 4 ≤ n := by omega
        rw [hf_rec n hn4]
        rcases IH (n - 3) (by omega) (by omega) with h | h <;> rw [h] <;> norm_num
  have hF_step : ∀ n : ℕ, 4 ≤ n → P11350876313186593922.f1 n = P11350876313186593922.f1 (n - 3) := by
    intro n hn
    rw [hf_rec n hn]
    rcases hF_val (n - 3) (by omega) with h | h <;> rw [h] <;> norm_num
  have hD : ∀ n : ℕ, 1 ≤ n → P11350876313186593922.f1 n = (P2366620083164869497.a n : ℚ) - (P2366620083164869497.a (n - 1) : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn
      by_cases hlt : n < 4
      · interval_cases n <;> norm_num [hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have hIH := IH (n - 3) (by omega) (by omega)
        rw [hF_step n hn4, hIH]
        have e : n - 3 - 1 = n - 4 := by omega
        rw [e]
        have hbQ := congrArg (fun x : ℤ => (x : ℚ)) (hb_rec n hn4)
        push_cast at hbQ
        rw [hbQ]
        ring
  have hA : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P11350876313186593922.f1 j) = (P2366620083164869497.a n : ℚ) := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ, hf0, hb0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hD (n + 1) (by omega)]
      have e : n + 1 - 1 = n := by omega
      rw [e]
      ring
  intro n
  simpa [P11350876313186593922.a, A047342] using hA n
