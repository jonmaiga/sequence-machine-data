import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2+gcd(2, n)]-1` -/
theorem A047280.P5569283857626945073.correct : A047280.P5569283857626945073.Spec := by
  have hf0 : ∀ j : ℕ, j % 2 = 0 → P5569283857626945073.f1 j = 4 := by
    intro j hj
    simp only [P5569283857626945073.f1, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec, hj]
    simp
  have hf1 : ∀ j : ℕ, j % 2 = 1 → P5569283857626945073.f1 j = 3 := by
    intro j hj
    simp only [P5569283857626945073.f1, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec, hj]
    simp
  have hfpair : ∀ k : ℕ, P5569283857626945073.f1 k + P5569283857626945073.f1 (k + 1) = 7 := by
    intro k
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by
      have h := Nat.mod_lt k (show 0 < 2 by norm_num)
      omega
    rcases hk with hk | hk
    · have h1 : (k + 1) % 2 = 1 := by omega
      rw [hf0 k hk, hf1 (k + 1) h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      rw [hf1 k hk, hf0 (k + 1) h1]
  have hB0 : A047280.P12146941231578351570.a 0 = 3 := by
    have hlt : (0 : ℕ) < ([(3 : ℤ)] : List ℤ).length := by
      show 0 < 1
      norm_num
    have h := SequenceMachineLib.rec_of_lt ([(3 : ℤ)] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) hlt
    simp only [A047280.P12146941231578351570.a]
    rw [h]
    simp
  have hBrec : ∀ n : ℕ, A047280.P12146941231578351570.a (n + 1) =
      7 * ((n : ℤ) + 2) - A047280.P12146941231578351570.a n - 5 := by
    intro n
    have hle : ([(3 : ℤ)] : List ℤ).length ≤ n + 1 := by
      show 1 ≤ n + 1
      omega
    have h := SequenceMachineLib.rec_of_le ([(3 : ℤ)] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) hle
    simp only [A047280.P12146941231578351570.a]
    rw [h]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (by omega : n < n + 1)]
    push_cast
    ring
  have hB1 : A047280.P12146941231578351570.a (0 + 1) = 6 := by
    have h := hBrec 0
    rw [hB0] at h
    norm_num at h
    exact h
  have hS0 : P5569283857626945073.a 0 = 3 := by
    have hf00 : P5569283857626945073.f1 0 = 4 := hf0 0 (by norm_num)
    simp [P5569283857626945073.a, hf00]
  have hS_succ : ∀ m : ℕ, P5569283857626945073.a (m + 1) =
      P5569283857626945073.a m + (P5569283857626945073.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P5569283857626945073.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hS1 : P5569283857626945073.a (0 + 1) = 6 := by
    have h := hS_succ 0
    rw [hS0] at h
    have hf11 : P5569283857626945073.f1 (0 + 1) = 3 := hf1 (0 + 1) (by norm_num)
    rw [hf11] at h
    norm_num at h
    exact h
  have hB2 : ∀ n : ℕ, A047280.P12146941231578351570.a ((n + 1) + 1) =
      A047280.P12146941231578351570.a n + 7 := by
    intro n
    have h1 := hBrec (n + 1)
    have h2 := hBrec n
    rw [h2] at h1
    push_cast at h1
    linarith
  have hS2 : ∀ n : ℕ, P5569283857626945073.a ((n + 1) + 1) =
      P5569283857626945073.a n + 7 := by
    intro n
    rw [hS_succ (n + 1), hS_succ n]
    have hp : (P5569283857626945073.f1 (n + 1) : ℤ) +
        (P5569283857626945073.f1 ((n + 1) + 1) : ℤ) = 7 := by
      exact_mod_cast hfpair (n + 1)
    linarith
  have hQ : ∀ n : ℕ, P5569283857626945073.a n =
      A047280.P12146941231578351570.a n ∧
      P5569283857626945073.a (n + 1) =
      A047280.P12146941231578351570.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [hS0, hB0]
      · rw [hS1, hB1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hS2 n, hB2 n, ih.1]
  intro n
  simp only [A047280, Nat.add_sub_cancel]
  exact (hQ n).1
