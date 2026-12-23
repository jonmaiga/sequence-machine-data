import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/(5-a(n-3))]` with `a(0)=3, a(1)=1, a(2)=1, a(3)=4` -/
theorem A047249.P4412720303326916355.correct : A047249.P4412720303326916355.Spec := by
  set b := A047249.P13199548698468958868.a with hbdef
  set f := A047249.P4412720303326916355.f1 with hfdef
  have hb0 : b 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [hbdef, A047249.P13199548698468958868.a] using h
  have hb1 : b 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [hbdef, A047249.P13199548698468958868.a] using h
  have hb2 : b 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [hbdef, A047249.P13199548698468958868.a] using h
  have hb3 : b 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [hbdef, A047249.P13199548698468958868.a] using h
  have hb_rec : ∀ n : ℕ, 4 ≤ n → b n = b (n - 1) + b (n - 3) - b (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [3, 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [hbdef, A047249.P13199548698468958868.a, h1, h3, h4] using h
  have hf0 : f 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [3, 1, 1, 4] (fun n g => 4 / (5 - g (n - 3))) (n := 0) (by simp)
    simpa [hfdef, A047249.P4412720303326916355.f1] using h
  have hf1 : f 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [3, 1, 1, 4] (fun n g => 4 / (5 - g (n - 3))) (n := 1) (by simp)
    simpa [hfdef, A047249.P4412720303326916355.f1] using h
  have hf2 : f 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [3, 1, 1, 4] (fun n g => 4 / (5 - g (n - 3))) (n := 2) (by simp)
    simpa [hfdef, A047249.P4412720303326916355.f1] using h
  have hf3 : f 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [3, 1, 1, 4] (fun n g => 4 / (5 - g (n - 3))) (n := 3) (by simp)
    simpa [hfdef, A047249.P4412720303326916355.f1] using h
  have hf_rec : ∀ n : ℕ, 4 ≤ n → f n = 4 / (5 - f (n - 3)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℚ) [3, 1, 1, 4] (fun n g => 4 / (5 - g (n - 3))) (n := n) (by simpa using hn)
    have h3 : n - 3 < n := by omega
    simpa [hfdef, A047249.P4412720303326916355.f1, h3] using h
  have hd_eq : ∀ n : ℕ, 4 ≤ n → b n - b (n - 1) = b (n - 3) - b (n - 4) := by
    intro n hn
    rw [hb_rec n hn]
    ring
  have hd14 : ∀ n : ℕ, 1 ≤ n → b n - b (n - 1) = 1 ∨ b n - b (n - 1) = 4 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH hn1
    by_cases hlt : n < 4
    · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have ih := IH (n - 3) (by omega) (by omega)
      have e : n - 3 - 1 = n - 4 := by omega
      rw [e] at ih
      rw [hd_eq n hn4]
      exact ih
  have hfd : ∀ n : ℕ, 1 ≤ n → f n = ((b n - b (n - 1) : ℤ) : ℚ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH hn1
    by_cases hlt : n < 4
    · interval_cases n <;> norm_num [hf1, hf2, hf3, hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have ih := IH (n - 3) (by omega) (by omega)
      have e : n - 3 - 1 = n - 4 := by omega
      rw [e] at ih
      have hval := hd14 (n - 3) (by omega)
      rw [e] at hval
      rw [hf_rec n hn4, ih, hd_eq n hn4]
      rcases hval with hv | hv <;> rw [hv] <;> norm_num
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), f j) = (b n : ℚ) := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ, hf0, hb0]
    | succ n IH =>
      have hfn : f (n + 1) = ((b (n + 1) - b n : ℤ) : ℚ) := by
        have h := hfd (n + 1) (by omega)
        simpa using h
      rw [Finset.sum_range_succ, IH, hfn]
      push_cast
      ring
  intro n
  simpa [A047249.P4412720303326916355.a, A047249, SequenceMachineLib.memo_apply, ← hfdef, ← hbdef] using hsum n
