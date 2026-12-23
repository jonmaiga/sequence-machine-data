import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)²]-4+n` -/
theorem A047352.P8091358356112021780.correct : A047352.P8091358356112021780.Spec := by
  intro n
  have hf_gcd : ∀ j : ℕ, P8091358356112021780.f1 j = Nat.gcd 2 j ^ 2 := by
    intro j
    simp only [P8091358356112021780.f1, SequenceMachineLib.memo_apply]
  have hf_even : ∀ j : ℕ, Even j → P8091358356112021780.f1 j = 4 := by
    intro j hj
    have hj2 : j % 2 = 0 := Nat.even_iff.mp hj
    rw [hf_gcd, Nat.gcd_rec, hj2]
    simp
  have hf_odd : ∀ j : ℕ, Odd j → P8091358356112021780.f1 j = 1 := by
    intro j hj
    have hj2 : j % 2 = 1 := Nat.odd_iff.mp hj
    rw [hf_gcd, Nat.gcd_rec, hj2]
    simp
  have hstep : ∀ n : ℕ, P8091358356112021780.a (n + 1) =
      P8091358356112021780.a n + (P8091358356112021780.f1 (n + 1) : ℤ) + 1 := by
    intro n
    simp only [P8091358356112021780.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hform : ∀ n : ℕ, P8091358356112021780.a n =
      2 * (n : ℤ) + 3 * (((n / 2 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero =>
      have hf0 : P8091358356112021780.f1 0 = 4 := hf_even 0 ⟨0, rfl⟩
      simp only [P8091358356112021780.a, SequenceMachineLib.memo_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hf0]
      norm_num
    | succ n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have hf1 : P8091358356112021780.f1 (n + 1) = 1 :=
          hf_odd (n + 1) (Nat.odd_iff.mpr (by omega))
        have hs := hstep n
        rw [hf1] at hs
        push_cast at hs
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hdivZ : (((n + 1) / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) := by
          exact_mod_cast hdiv
        omega
      · have hf1 : P8091358356112021780.f1 (n + 1) = 4 :=
          hf_even (n + 1) (Nat.even_iff.mpr (by omega))
        have hs := hstep n
        rw [hf1] at hs
        push_cast at hs
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        have hdivZ : (((n + 1) / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) + 1 := by
          exact_mod_cast hdiv
        omega
  have hb0 : P16406665835080388334.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([(0 : ℤ)] : List ℤ).length := by simp
    simp only [P16406665835080388334.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb_succ : ∀ n : ℕ, P16406665835080388334.a (n + 1) =
      7 * ((n : ℤ) + 2) - P16406665835080388334.a n - 12 := by
    intro n
    have hlen : ([(0 : ℤ)] : List ℤ).length ≤ n + 1 := by simp
    simp only [P16406665835080388334.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    simp only [Nat.add_sub_cancel, if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hmain : ∀ n : ℕ, P8091358356112021780.a n =
      P16406665835080388334.a n := by
    intro n
    induction n with
    | zero =>
      rw [hb0]
      simpa using hform 0
    | succ n ih =>
      rw [hb_succ n, ← ih]
      have h1 := hform n
      have h2 := hform (n + 1)
      have hdiv : (n + 1) / 2 + n / 2 = n := by omega
      have hdivZ : (((n + 1) / 2 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hdiv
      omega
  simp only [A047352, Nat.add_sub_cancel]
  exact hmain n
