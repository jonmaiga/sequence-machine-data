import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(3*n, char[2*n])` -/
theorem A047241.P8936023102761333976.correct : A047241.P8936023102761333976.Spec := by
  intro n
  have hf1 : ∀ j : ℕ, P8936023102761333976.f1 j = 2 * j := by
    intro j
    simp only [P8936023102761333976.f1, SequenceMachineLib.memo_apply]
  have hequiv : ∀ m : ℕ, (∃ j, P8936023102761333976.f1 j = m) ↔ m % 2 = 0 := by
    intro m
    constructor
    · rintro ⟨j, hj⟩
      rw [hf1 j] at hj
      omega
    · intro hmod
      refine ⟨m / 2, ?_⟩
      rw [hf1 (m / 2)]
      omega
  have key : ∀ m : ℕ, Nat.xor (2 * m) 1 = 2 * m + 1 := by
    intro m
    first
      | apply Nat.eq_of_testBit_eq
      | apply Nat.ext_bitwise
    intro i
    cases i with
    | zero => simp
    | succ k =>
        have hdiv1 : (2 * m) / 2 = m := by omega
        have hdiv2 : (2 * m + 1) / 2 = m := by omega
        simp [Nat.testBit_succ, hdiv1, hdiv2]
  have htarget : ∀ m : ℕ, P8936023102761333976.a m = 3 * m + (if m % 2 = 0 then 1 else 0) := by
    intro m
    simp only [P8936023102761333976.a, SequenceMachineLib.memo_apply]
    by_cases hm : m % 2 = 0
    · have hex : ∃ j, P8936023102761333976.f1 j = m := (hequiv m).mpr hm
      rw [if_pos hex, if_pos hm]
      obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rw [show 3 * (2 * k) = 2 * (3 * k) by ring, key]
    · have hnot : ¬ ∃ j, P8936023102761333976.f1 j = m := by
        intro h
        exact hm ((hequiv m).mp h)
      rw [if_neg hnot, if_neg hm]
      simp
  have hB0 : P5476610723129142598.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1] (fun m a => (6 * (m + 1) : ℤ) - a (m - 1) - 8) (n := 0) (by decide)
    simpa [P5476610723129142598.a] using h
  have hBsucc : ∀ n : ℕ, P5476610723129142598.a (n + 1) = 6 * ((n : ℤ) + 2) - P5476610723129142598.a n - 8 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [1] (fun m a => (6 * (m + 1) : ℤ) - a (m - 1) - 8) (n := n + 1) (by simp)
    simp only [P5476610723129142598.a]
    simp [Nat.lt_succ_self] at h
    omega
  have hA : ∀ n : ℕ, A047241 (n + 1) = P5476610723129142598.a n := by
    intro n
    simp [A047241]
  induction n with
  | zero =>
      rw [hA 0, htarget 0, hB0]
      norm_num
  | succ n ih =>
      show (P8936023102761333976.a (n + 1) : ℤ) = A047241 (n + 1 + 1)
      rw [hA (n + 1), htarget (n + 1)]
      rw [hA n, htarget n] at ih
      have hb := hBsucc n
      by_cases hpar : n % 2 = 0
      · have h1 : ¬ (n + 1) % 2 = 0 := by omega
        rw [if_pos hpar] at ih
        rw [if_neg h1]
        omega
      · have h1 : (n + 1) % 2 = 0 := by omega
        rw [if_neg hpar] at ih
        rw [if_pos h1]
        omega
