import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=2` -/
theorem A047388.P12074559063287429766.correct : A047388.P12074559063287429766.Spec := by
  have hf0 : P12074559063287429766.f1 0 = 0 := by
    unfold P12074559063287429766.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P12074559063287429766.f1 1 = 1 := by
    unfold P12074559063287429766.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P12074559063287429766.f1 2 = 1 := by
    unfold P12074559063287429766.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf3 : P12074559063287429766.f1 3 = 3 := by
    unfold P12074559063287429766.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf4 : P12074559063287429766.f1 4 = 2 := by
    unfold P12074559063287429766.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ n : ℕ, 5 ≤ n →
      P12074559063287429766.f1 n = Nat.gcd 6 (P12074559063287429766.f1 (n - 4)) := by
    intro n hn
    unfold P12074559063287429766.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 4 < n by omega]
  have hb0 : A047388.P13589031924745103338.a 0 = 0 := by
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb1 : A047388.P13589031924745103338.a 1 = 1 := by
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb2 : A047388.P13589031924745103338.a 2 = 2 := by
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb3 : A047388.P13589031924745103338.a 3 = 5 := by
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb4 : A047388.P13589031924745103338.a 4 = 7 := by
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb_step : ∀ n : ℕ, 5 ≤ n →
      A047388.P13589031924745103338.a n =
        A047388.P13589031924745103338.a (n - 1) +
        A047388.P13589031924745103338.a (n - 4) -
        A047388.P13589031924745103338.a (n - 5) := by
    intro n hn
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hf_window : ∀ n : ℕ,
      (P12074559063287429766.f1 (n + 1) = 1 ∨ P12074559063287429766.f1 (n + 1) = 2 ∨
        P12074559063287429766.f1 (n + 1) = 3) ∧
      (P12074559063287429766.f1 (n + 2) = 1 ∨ P12074559063287429766.f1 (n + 2) = 2 ∨
        P12074559063287429766.f1 (n + 2) = 3) ∧
      (P12074559063287429766.f1 (n + 3) = 1 ∨ P12074559063287429766.f1 (n + 3) = 2 ∨
        P12074559063287429766.f1 (n + 3) = 3) ∧
      (P12074559063287429766.f1 (n + 4) = 1 ∨ P12074559063287429766.f1 (n + 4) = 2 ∨
        P12074559063287429766.f1 (n + 4) = 3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Or.inl ?_, Or.inl ?_, Or.inr (Or.inr ?_), Or.inr (Or.inl ?_)⟩ <;>
        simp [hf1, hf2, hf3, hf4]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hstep := hf_step (k + 5) (by omega)
      rw [show k + 5 - 4 = k + 1 by omega] at hstep
      have h5 : P12074559063287429766.f1 (k + 5) = 1 ∨
          P12074559063287429766.f1 (k + 5) = 2 ∨
          P12074559063287429766.f1 (k + 5) = 3 := by
        rcases h1 with h | h | h
        · rw [h] at hstep
          left
          rw [hstep]
          decide
        · rw [h] at hstep
          right
          left
          rw [hstep]
          decide
        · rw [h] at hstep
          right
          right
          rw [hstep]
          decide
      exact ⟨h2, h3, h4, h5⟩
  have hf_gcd : ∀ k : ℕ,
      P12074559063287429766.f1 (k + 5) = P12074559063287429766.f1 (k + 1) := by
    intro k
    have hmem := (hf_window k).1
    have hstep := hf_step (k + 5) (by omega)
    rw [show k + 5 - 4 = k + 1 by omega] at hstep
    rcases hmem with h | h | h
    · rw [h] at hstep
      rw [hstep, h]
      decide
    · rw [h] at hstep
      rw [hstep, h]
      decide
    · rw [h] at hstep
      rw [hstep, h]
      decide
  have ha0 : (P12074559063287429766.a 0 : ℤ) = 0 := by
    simp [P12074559063287429766.a, SequenceMachineLib.memo_apply, hf0]
  have hsum_succ : ∀ m : ℕ, (P12074559063287429766.a (m + 1) : ℤ) =
      (P12074559063287429766.a m : ℤ) + (P12074559063287429766.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P12074559063287429766.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  have ha1 : (P12074559063287429766.a 1 : ℤ) = 1 := by
    simpa [ha0, hf1] using hsum_succ 0
  have ha2 : (P12074559063287429766.a 2 : ℤ) = 2 := by
    simpa [ha1, hf2] using hsum_succ 1
  have ha3 : (P12074559063287429766.a 3 : ℤ) = 5 := by
    simpa [ha2, hf3] using hsum_succ 2
  have ha4 : (P12074559063287429766.a 4 : ℤ) = 7 := by
    simpa [ha3, hf4] using hsum_succ 3
  have hmain_window : ∀ n : ℕ,
      (P12074559063287429766.a n : ℤ) = A047388.P13589031924745103338.a n ∧
      (P12074559063287429766.a (n + 1) : ℤ) =
        A047388.P13589031924745103338.a (n + 1) ∧
      (P12074559063287429766.a (n + 2) : ℤ) =
        A047388.P13589031924745103338.a (n + 2) ∧
      (P12074559063287429766.a (n + 3) : ℤ) =
        A047388.P13589031924745103338.a (n + 3) ∧
      (P12074559063287429766.a (n + 4) : ℤ) =
        A047388.P13589031924745103338.a (n + 4) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := ih
      have hlast : (P12074559063287429766.a (k + 5) : ℤ) =
          A047388.P13589031924745103338.a (k + 5) := by
        have hb := hb_step (k + 5) (by omega)
        rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 4 = k + 1 by omega,
          show k + 5 - 5 = k by omega] at hb
        have hsum5 : (P12074559063287429766.a (k + 5) : ℤ) =
            (P12074559063287429766.a (k + 4) : ℤ) +
            (P12074559063287429766.f1 (k + 5) : ℤ) := by
          have h := hsum_succ (k + 4)
          rwa [show k + 4 + 1 = k + 5 by omega] at h
        have hsum1 : (P12074559063287429766.a (k + 1) : ℤ) =
            (P12074559063287429766.a k : ℤ) +
            (P12074559063287429766.f1 (k + 1) : ℤ) := hsum_succ k
        have hfz : (P12074559063287429766.f1 (k + 5) : ℤ) =
            (P12074559063287429766.f1 (k + 1) : ℤ) := by
          exact_mod_cast hf_gcd k
        rw [hsum5, hb, ← ih4, ← ih1, ← ih0, hsum1, ← hfz]
        ring
      exact ⟨ih1, ih2, ih3, ih4, hlast⟩
  intro n
  have hmain : (P12074559063287429766.a n : ℤ) =
      A047388.P13589031924745103338.a n := (hmain_window n).1
  rw [hmain]
  simp only [A047388, Nat.add_sub_cancel]
