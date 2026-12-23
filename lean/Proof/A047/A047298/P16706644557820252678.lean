import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-4))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2, a(4)=2` -/
theorem A047298.P16706644557820252678.correct : A047298.P16706644557820252678.Spec := by
  have hf0 : P16706644557820252678.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) (n := 0) (by norm_num)
    exact h
  have hf1 : P16706644557820252678.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) (n := 1) (by norm_num)
    exact h
  have hf2 : P16706644557820252678.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) (n := 2) (by norm_num)
    exact h
  have hf3 : P16706644557820252678.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) (n := 3) (by norm_num)
    exact h
  have hf4 : P16706644557820252678.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) (n := 4) (by norm_num)
    exact h
  have hf_step : ∀ n, 5 ≤ n → P16706644557820252678.f1 n = P16706644557820252678.f1 (n - 4) := by
    intro n hn
    show SequenceMachineLib.rec [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) n =
      SequenceMachineLib.rec [1, 2, 1, 2, 2] (fun n f1 => f1 (n - 4)) (n - 4)
    rw [SequenceMachineLib.rec_of_le _ _ (show 5 ≤ n by omega)]
    simp [show n - 4 < n by omega]
  have hsum4 : ∀ n, P16706644557820252678.f1 (n + 1) + P16706644557820252678.f1 (n + 2) +
      P16706644557820252678.f1 (n + 3) + P16706644557820252678.f1 (n + 4) = 7 := by
    intro n
    induction n with
    | zero =>
      show P16706644557820252678.f1 1 + P16706644557820252678.f1 2 +
        P16706644557820252678.f1 3 + P16706644557820252678.f1 4 = 7
      rw [hf1, hf2, hf3, hf4]
    | succ n ih =>
      have h5 : P16706644557820252678.f1 (n + 5) = P16706644557820252678.f1 (n + 1) := by
        have h := hf_step (n + 5) (by omega)
        rw [show n + 5 - 4 = n + 1 by omega] at h
        exact h
      show P16706644557820252678.f1 (n + 2) + P16706644557820252678.f1 (n + 3) +
        P16706644557820252678.f1 (n + 4) + P16706644557820252678.f1 (n + 5) = 7
      omega
  have ha_succ : ∀ n, P16706644557820252678.a (n + 1) =
      P16706644557820252678.a n + P16706644557820252678.f1 (n + 1) := by
    intro n
    show (∑ j ∈ Finset.range (n + 1 + 1), P16706644557820252678.f1 j) =
      (∑ j ∈ Finset.range (n + 1), P16706644557820252678.f1 j) + P16706644557820252678.f1 (n + 1)
    exact Finset.sum_range_succ _ _
  have ha4 : ∀ n, P16706644557820252678.a (n + 4) = P16706644557820252678.a n + 7 := by
    intro n
    have s1 : P16706644557820252678.a (n + 4) =
        P16706644557820252678.a (n + 3) + P16706644557820252678.f1 (n + 4) := ha_succ (n + 3)
    have s2 : P16706644557820252678.a (n + 3) =
        P16706644557820252678.a (n + 2) + P16706644557820252678.f1 (n + 3) := ha_succ (n + 2)
    have s3 : P16706644557820252678.a (n + 2) =
        P16706644557820252678.a (n + 1) + P16706644557820252678.f1 (n + 2) := ha_succ (n + 1)
    have s4 : P16706644557820252678.a (n + 1) =
        P16706644557820252678.a n + P16706644557820252678.f1 (n + 1) := ha_succ n
    have hs := hsum4 n
    omega
  have ha0v : P16706644557820252678.a 0 = 1 := by
    show (∑ j ∈ Finset.range (0 + 1), P16706644557820252678.f1 j) = 1
    simp [Finset.sum_range_succ, hf0]
  have ha1v : P16706644557820252678.a 1 = 3 := by
    show (∑ j ∈ Finset.range (1 + 1), P16706644557820252678.f1 j) = 3
    simp [Finset.sum_range_succ, hf0, hf1]
  have ha2v : P16706644557820252678.a 2 = 4 := by
    show (∑ j ∈ Finset.range (2 + 1), P16706644557820252678.f1 j) = 4
    simp [Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3v : P16706644557820252678.a 3 = 6 := by
    show (∑ j ∈ Finset.range (3 + 1), P16706644557820252678.f1 j) = 6
    simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hRcanon : ∀ n, A047298 (n + 1) =
      ⌈(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌉ := fun n => rfl
  have hg4 : ∀ n, A047298 ((n + 4) + 1) = A047298 (n + 1) + 7 := by
    intro n
    rw [hRcanon (n + 4), hRcanon n]
    have e1 : (7 * ((n + 4 : ℕ) : ℚ) + 2) / 2 = (7 * (n : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ) := by
      push_cast; ring
    rw [e1, Int.ceil_add_intCast]
    have e2gen : ∀ k : ℤ, (((k + 14 : ℤ) : ℚ) / 2) = ((k : ℚ) / 2) + ((7 : ℤ) : ℚ) := by
      intro k; push_cast; ring
    rw [e2gen, Int.ceil_add_intCast]
  have hb0 : ((P16706644557820252678.a 0 : ℤ) = A047298 (0 + 1)) := by
    rw [ha0v, hRcanon 0]; norm_num
  have hb1 : ((P16706644557820252678.a 1 : ℤ) = A047298 (1 + 1)) := by
    rw [ha1v, hRcanon 1]; norm_num
  have hb2 : ((P16706644557820252678.a 2 : ℤ) = A047298 (2 + 1)) := by
    rw [ha2v, hRcanon 2]; norm_num
  have hb3 : ((P16706644557820252678.a 3 : ℤ) = A047298 (3 + 1)) := by
    rw [ha3v, hRcanon 3]; norm_num
  have hTstep : ∀ n, ((P16706644557820252678.a n : ℤ) = A047298 (n + 1)) →
      ((P16706644557820252678.a (n + 4) : ℤ) = A047298 ((n + 4) + 1)) := by
    intro n hn
    have hL : ((P16706644557820252678.a (n + 4) : ℤ)) =
        ((P16706644557820252678.a n : ℤ)) + 7 := by
      rw [ha4 n]; push_cast; ring
    rw [hL, hg4 n, hn]
  have hQ : ∀ n, ((P16706644557820252678.a n : ℤ) = A047298 (n + 1)) ∧
      ((P16706644557820252678.a (n + 1) : ℤ) = A047298 ((n + 1) + 1)) ∧
      ((P16706644557820252678.a (n + 2) : ℤ) = A047298 ((n + 2) + 1)) ∧
      ((P16706644557820252678.a (n + 3) : ℤ) = A047298 ((n + 3) + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨hb0, hb1, hb2, hb3⟩
    | succ n ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      exact ⟨h1, h2, h3, hTstep n h0⟩
  intro n
  exact (hQ n).1
