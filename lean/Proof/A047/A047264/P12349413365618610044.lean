import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[or(1, n²)]+n` -/
theorem A047264.P12349413365618610044.correct : A047264.P12349413365618610044.Spec := by
  intro n
  have hlor_even : ∀ m : ℕ, Nat.lor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
        simp [Nat.testBit_lor, Nat.testBit_zero]
    | succ j =>
        change (((1 : ℕ) ||| 2 * m).testBit (j + 1) = (2 * m + 1).testBit (j + 1))
        rw [Nat.testBit_lor]
        simp only [Nat.testBit_succ]
        have h1 : (1 : ℕ) / 2 = 0 := by norm_num
        have h2 : (2 * m) / 2 = m := by omega
        have h3 : (2 * m + 1) / 2 = m := by omega
        rw [h1, h2, h3]
        simp
  have hlor_odd : ∀ m : ℕ, Nat.lor 1 (2 * m + 1) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
        simp [Nat.testBit_lor, Nat.testBit_zero]
    | succ j =>
        change (((1 : ℕ) ||| 2 * m + 1).testBit (j + 1) = (2 * m + 1).testBit (j + 1))
        rw [Nat.testBit_lor]
        simp only [Nat.testBit_succ]
        have h1 : (1 : ℕ) / 2 = 0 := by norm_num
        have h2 : (2 * m + 1) / 2 = m := by omega
        rw [h1, h2]
        simp
  have hf_even : ∀ k : ℕ, P12349413365618610044.f1 (2 * k) = (2 * k) ^ 2 + 1 := by
    intro k
    simp only [P12349413365618610044.f1, SequenceMachineLib.memo_apply]
    have hexp : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    rw [hexp, hlor_even (2 * k ^ 2)]
  have hf_odd : ∀ k : ℕ, P12349413365618610044.f1 (2 * k + 1) = (2 * k + 1) ^ 2 := by
    intro k
    simp only [P12349413365618610044.f1, SequenceMachineLib.memo_apply]
    have hexp : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [hexp, hlor_odd (2 * k ^ 2 + 2 * k)]
  have hb0 : A047264.P12676331808566527065.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 7) (n := 0)
      (by simp only [List.length_singleton]; omega)
    simp only [A047264.P12676331808566527065.a]
    simpa using h
  have hb_succ : ∀ m : ℕ, A047264.P12676331808566527065.a (m + 1) =
      6 * ((m : ℤ) + 2) - A047264.P12676331808566527065.a m - 7 := by
    intro m
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 7) (n := m + 1)
      (by simp only [List.length_singleton]; omega)
    simp only [A047264.P12676331808566527065.a]
    rw [h]
    simp <;> push_cast <;> ring
  have hb_pair : ∀ k : ℕ, A047264.P12676331808566527065.a (2 * k) = 6 * (k : ℤ) ∧
      A047264.P12676331808566527065.a (2 * k + 1) = 6 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩
        · simpa using hb0
        · have h1 := hb_succ 0
          rw [hb0] at h1
          simpa using h1
    | succ k ih =>
        obtain ⟨ih_even, ih_odd⟩ := ih
        have heven : A047264.P12676331808566527065.a (2 * (k + 1)) =
            6 * (((k + 1 : ℕ) : ℤ)) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hb_succ (2 * k + 1), ih_odd]
          push_cast
          ring
        have hodd : A047264.P12676331808566527065.a (2 * (k + 1) + 1) =
            6 * (((k + 1 : ℕ) : ℤ)) + 5 := by
          rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by ring, hb_succ (2 * (k + 1)), heven]
          push_cast
          ring
        exact ⟨heven, hodd⟩
  obtain ⟨t, ht⟩ : ∃ t, n = 2 * t ∨ n = 2 * t + 1 := ⟨n / 2, by omega⟩
  rcases ht with rfl | rfl
  · simp only [P12349413365618610044.a, SequenceMachineLib.memo_apply,
      A047264, Nat.add_sub_cancel]
    rw [hf_even t, hf_odd t, (hb_pair t).1]
    push_cast
    ring
  · have hf_next : P12349413365618610044.f1 (2 * t + 1 + 1) = (2 * t + 1 + 1) ^ 2 + 1 := by
      have harg : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
      rw [harg, hf_even (t + 1)]
    simp only [P12349413365618610044.a, SequenceMachineLib.memo_apply,
      A047264, Nat.add_sub_cancel]
    rw [hf_next, hf_odd t, (hb_pair t).2]
    push_cast
    ring
