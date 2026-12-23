import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, n+3)-n]-1` -/
theorem A047276.P1693569701144822438.correct : A047276.P1693569701144822438.Spec := by
  intro n
  have htest : ∀ a b i : ℕ, Nat.testBit (Nat.lor a b) i =
      (Nat.testBit a i || Nat.testBit b i) := by
    intro a b i
    show Nat.testBit (a ||| b) i =
      (Nat.testBit a i || Nat.testBit b i)
    rw [Nat.testBit_lor]
  have hf_even : ∀ k, P1693569701144822438.f1 (2 * k) = 3 := by
    intro k
    have hlor : Nat.lor 1 (2 * k + 3) = 2 * k + 3 := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_lor]
      | succ j =>
        show Nat.testBit (Nat.lor 1 (2 * k + 3)) (j + 1) =
          Nat.testBit (2 * k + 3) (j + 1)
        have hd : (2 * k + 3) / 2 = k + 1 := by omega
        have e1 : Nat.testBit 1 (j + 1) = false := by
          rw [Nat.testBit_succ]
          simp
        have e2 : Nat.testBit (2 * k + 3) (j + 1) = Nat.testBit (k + 1) j := by
          rw [Nat.testBit_succ, hd]
        rw [htest, e1, e2]
        simp
    show (Nat.lor 1 (2 * k + 3) : ℤ) - ((2 * k : ℕ) : ℤ) = 3
    rw [hlor]
    push_cast
    ring
  have hf_odd : ∀ k, P1693569701144822438.f1 (2 * k + 1) = 4 := by
    intro k
    have hlor : Nat.lor 1 (2 * k + 1 + 3) = 2 * k + 1 + 4 := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_lor] <;> omega
      | succ j =>
        show Nat.testBit (Nat.lor 1 (2 * k + 1 + 3)) (j + 1) =
          Nat.testBit (2 * k + 1 + 4) (j + 1)
        have hd1 : (2 * k + 1 + 3) / 2 = k + 2 := by omega
        have hd2 : (2 * k + 1 + 4) / 2 = k + 2 := by omega
        have e1 : Nat.testBit 1 (j + 1) = false := by
          rw [Nat.testBit_succ]
          simp
        have e2 : Nat.testBit (2 * k + 1 + 3) (j + 1) =
            Nat.testBit (k + 2) j := by
          rw [Nat.testBit_succ, hd1]
        have e3 : Nat.testBit (2 * k + 1 + 4) (j + 1) =
            Nat.testBit (k + 2) j := by
          rw [Nat.testBit_succ, hd2]
        rw [htest, e1, e2, e3]
        simp
    show (Nat.lor 1 (2 * k + 1 + 3) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = 4
    rw [hlor]
    push_cast
    ring
  have hf0 : P1693569701144822438.f1 0 = 3 := by
    simpa using hf_even 0
  have hf1 : P1693569701144822438.f1 1 = 4 := by
    simpa using hf_odd 0
  have hAstep : ∀ m, P1693569701144822438.a (m + 1) =
      P1693569701144822438.a m + P1693569701144822438.f1 (m + 1) := by
    intro m
    show (∑ j ∈ Finset.range (m + 1 + 1), P1693569701144822438.f1 j) - 1 =
      (∑ j ∈ Finset.range (m + 1), P1693569701144822438.f1 j) - 1 +
        P1693569701144822438.f1 (m + 1)
    rw [Finset.sum_range_succ]
    ring
  have ha0 : P1693569701144822438.a 0 = 2 := by
    show (∑ j ∈ Finset.range (0 + 1), P1693569701144822438.f1 j) - 1 = 2
    simp [hf0]
  have ha1 : P1693569701144822438.a 1 = 6 := by
    have h := hAstep 0
    simpa [ha0, hf1] using h
  have hB0 : P16660168488954150378.a 0 = 2 := by
    have hrec := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by simp)
    show SequenceMachineLib.rec ([2] : List ℤ) _ 0 = 2
    rw [hrec] <;> simp
  have hBsucc : ∀ m, P16660168488954150378.a (m + 1) =
      7 * ((m : ℤ) + 2) - P16660168488954150378.a m - 6 := by
    intro m
    have hrec := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := m + 1) (by simp)
    show SequenceMachineLib.rec ([2] : List ℤ) _ (m + 1) =
      7 * ((m : ℤ) + 2) - SequenceMachineLib.rec ([2] : List ℤ) _ m - 6
    rw [hrec]
    have hlt : m < m + 1 := Nat.lt_succ_self m
    simp [hlt] <;> push_cast <;> ring
  have hB1 : P16660168488954150378.a 1 = 6 := by
    have h := hBsucc 0
    rw [hB0] at h
    norm_num at h
    exact h
  have hA : ∀ k, P1693569701144822438.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      P1693569701144822438.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa [ha0]
      · simpa [ha1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hfirst : P1693569701144822438.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        have e2 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
        rw [e1, hAstep (2 * k + 1), ih1, e2, hf_even (k + 1)]
        push_cast
        ring
      have hsecond : P1693569701144822438.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [hAstep (2 * (k + 1)), hfirst, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨hfirst, hsecond⟩
  have hB : ∀ k, P16660168488954150378.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      P16660168488954150378.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa [hB0]
      · simpa [hB1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hfirst : P16660168488954150378.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e1, hBsucc (2 * k + 1), ih1]
        push_cast
        ring
      have hsecond : P16660168488954150378.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [hBsucc (2 * (k + 1)), hfirst]
        push_cast
        ring
      exact ⟨hfirst, hsecond⟩
  show P1693569701144822438.a n = P16660168488954150378.a n
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have h2 : n = 2 * k := by omega
    rw [h2, (hA k).1, (hB k).1]
  · obtain ⟨k, hk⟩ := hn
    rw [hk, (hA k).2, (hB k).2]
