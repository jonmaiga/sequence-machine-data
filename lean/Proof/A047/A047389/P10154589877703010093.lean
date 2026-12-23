import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(and(1, n)-2)²]+n-1` -/
theorem A047389.P10154589877703010093.correct : A047389.P10154589877703010093.Spec := by
  have hb0 : A047389.P16483093251833599779.a 0 = 3 := by
    have hlen : 0 < [(3 : ℤ)].length := by decide
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) hlen
    simpa [A047389.P16483093251833599779.a] using h
  have hb_succ : ∀ k : ℕ, A047389.P16483093251833599779.a (k + 1) =
      7 * ((k : ℤ) + 2) - A047389.P16483093251833599779.a k - 6 := by
    intro k
    have hlen : [(3 : ℤ)].length ≤ k + 1 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) hlen
    have h' : A047389.P16483093251833599779.a (k + 1) =
        7 * (((k + 1 : ℕ) : ℤ) + 1) - A047389.P16483093251833599779.a k - 6 := by
      simpa [A047389.P16483093251833599779.a] using h
    rw [h']
    push_cast
    ring
  have hf_val : ∀ n : ℕ, P10154589877703010093.f1 n =
      if n % 2 = 1 then 1 else 4 := by
    intro n
    have hland : Nat.land 1 n = n % 2 := by simp
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt := Nat.mod_lt n (show 0 < 2 by norm_num)
      omega
    simp only [P10154589877703010093.f1, SequenceMachineLib.memo_apply, hland]
    rcases hmod with h0 | h1
    · norm_num [h0]
    · norm_num [h1]
  have hfpair : ∀ n : ℕ, P10154589877703010093.f1 (n + 1) +
      P10154589877703010093.f1 ((n + 1) + 1) = 5 := by
    intro n
    rw [hf_val (n + 1), hf_val ((n + 1) + 1)]
    have hmod : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by
      have hlt := Nat.mod_lt (n + 1) (show 0 < 2 by norm_num)
      omega
    rcases hmod with h0 | h1
    · have hne : ¬ ((n + 1) % 2 = 1) := by omega
      have heq : ((n + 1) + 1) % 2 = 1 := by omega
      rw [if_neg hne, if_pos heq]
      norm_num
    · have hne : ¬ (((n + 1) + 1) % 2 = 1) := by omega
      rw [if_pos h1, if_neg hne]
      norm_num
  have hL_succ : ∀ k : ℕ, P10154589877703010093.a (k + 1) =
      P10154589877703010093.a k + P10154589877703010093.f1 (k + 1) + 1 := by
    intro k
    simp only [P10154589877703010093.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have hf0 : P10154589877703010093.f1 0 = 4 := by
    simp [P10154589877703010093.f1]
  have hL0 : P10154589877703010093.a 0 = 3 := by
    simp only [P10154589877703010093.a, SequenceMachineLib.memo_apply,
      Nat.zero_add, Finset.sum_range_one, hf0]
    norm_num
  have hf1one : P10154589877703010093.f1 (0 + 1) = 1 := by
    simp [P10154589877703010093.f1]
  have hL1 : P10154589877703010093.a (0 + 1) = 5 := by
    rw [hL_succ 0, hL0, hf1one]
    norm_num
  have key : ∀ n : ℕ, P10154589877703010093.a n =
        A047389.P16483093251833599779.a n ∧
      P10154589877703010093.a (n + 1) =
        A047389.P16483093251833599779.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [hL0, hb0]
      · rw [hL1, hb_succ 0, hb0]
        norm_num
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      have hLk1 := hL_succ k
      have hLk2 := hL_succ (k + 1)
      have hbk1 := hb_succ k
      have hbk2 := hb_succ (k + 1)
      have hfk := hfpair k
      push_cast at hbk2
      linarith
  intro n
  simpa [A047389] using (key n).1
