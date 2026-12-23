import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, n%2)]-4` -/
theorem A047358.P1947467413721040782.correct : A047358.P1947467413721040782.Spec := by
  intro n
  have hf_even : ∀ k : ℕ, P1947467413721040782.f1 (2 * k) = 6 := by
    intro k
    have hmod : (2 * k) % 2 = 0 := by omega
    simp [P1947467413721040782.f1, hmod]
  have hf_odd : ∀ k : ℕ, P1947467413721040782.f1 (2 * k + 1) = 1 := by
    intro k
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [P1947467413721040782.f1, hmod]
  have hb0 : A047358.P8198623027972847726.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (n := 0) (by simp)
    simpa [A047358.P8198623027972847726.a] using h
  have hb_succ : ∀ n : ℕ, A047358.P8198623027972847726.a (n + 1) =
      7 * (n : ℤ) + 5 - A047358.P8198623027972847726.a n := by
    intro n
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (n := n + 1) (by simp)
    simp only [A047358.P8198623027972847726.a]
    rw [h]
    simp only [Nat.add_sub_cancel, if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hb_pair : ∀ k : ℕ,
      A047358.P8198623027972847726.a (2 * k) = 7 * (k : ℤ) + 2 ∧
        A047358.P8198623027972847726.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [hb0]
      · have h1 := hb_succ 0
        rw [hb0] at h1
        simpa using h1
    | succ k ih =>
      have h_even : A047358.P8198623027972847726.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hb_succ (2 * k + 1), ih.2]
        push_cast
        ring
      have h_odd : A047358.P8198623027972847726.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have e : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by ring
        rw [e, hb_succ (2 * (k + 1)), h_even]
        push_cast
        ring
      exact ⟨h_even, h_odd⟩
  have hsum_pair : ∀ k : ℕ,
      (∑ j ∈ Finset.range (2 * k + 1), P1947467413721040782.f1 j) = 7 * k + 6 ∧
        (∑ j ∈ Finset.range (2 * k + 2), P1947467413721040782.f1 j) = 7 * k + 7 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [Finset.sum_range_succ, hf_even 0, hf_odd 0]
      · simp [Finset.sum_range_succ, hf_even 0, hf_odd 0]
    | succ k ih =>
      have h1 : (∑ j ∈ Finset.range (2 * (k + 1) + 1),
          P1947467413721040782.f1 j) = 7 * (k + 1) + 6 := by
        have e : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
        rw [e, Finset.sum_range_succ, ih.2]
        have e2 : 2 * k + 2 = 2 * (k + 1) := by ring
        rw [e2, hf_even (k + 1)]
        ring
      have h2 : (∑ j ∈ Finset.range (2 * (k + 1) + 2),
          P1947467413721040782.f1 j) = 7 * (k + 1) + 7 := by
        have e : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by ring
        rw [e, Finset.sum_range_succ, h1, hf_odd (k + 1)]
      exact ⟨h1, h2⟩
  have ha_pair : ∀ k : ℕ,
      P1947467413721040782.a (2 * k) = 7 * (k : ℤ) + 2 ∧
        P1947467413721040782.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    obtain ⟨hs1, hs2⟩ := hsum_pair k
    constructor
    · simp only [P1947467413721040782.a, SequenceMachineLib.memo_apply]
      rw [hs1]
      push_cast
      ring
    · simp only [P1947467413721040782.a, SequenceMachineLib.memo_apply]
      have e : (2 * k + 1) + 1 = 2 * k + 2 := by ring
      rw [e, hs2]
      push_cast
      ring
  simp only [A047358, Nat.add_sub_cancel]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h | h
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn]
    exact (ha_pair (n / 2)).1.trans (hb_pair (n / 2)).1.symm
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn]
    exact (ha_pair (n / 2)).2.trans (hb_pair (n / 2)).2.symm
