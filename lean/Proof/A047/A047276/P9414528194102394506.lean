import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-gcd(2, n)]-1` -/
theorem A047276.P9414528194102394506.correct : A047276.P9414528194102394506.Spec := by
  have hf_even : ∀ k : ℕ, P9414528194102394506.f1 (2 * k) = 3 := by
    intro k
    have hgcd : Nat.gcd 2 (2 * k) = 2 := by
      rw [Nat.gcd_rec]
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hmod]
      simp
    simp only [P9414528194102394506.f1, SequenceMachineLib.memo_apply, hgcd]
    norm_num
  have hf_odd : ∀ k : ℕ, P9414528194102394506.f1 (2 * k + 1) = 4 := by
    intro k
    have hgcd : Nat.gcd 2 (2 * k + 1) = 1 := by
      rw [Nat.gcd_rec]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [hmod]
      simp
    simp only [P9414528194102394506.f1, SequenceMachineLib.memo_apply, hgcd]
    norm_num
  have hstepL : ∀ m : ℕ, P9414528194102394506.a (m + 1) =
      P9414528194102394506.a m + P9414528194102394506.f1 (m + 1) := by
    intro m
    simp only [P9414528194102394506.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hf0 : P9414528194102394506.f1 0 = 3 := by
    simpa using hf_even 0
  have ha0 : P9414528194102394506.a 0 = 2 := by
    simp [P9414528194102394506.a, Finset.sum_range_succ, hf0]
  have ha1 : P9414528194102394506.a 1 = 6 := by
    have hf1 : P9414528194102394506.f1 1 = 4 := by
      simpa using hf_odd 0
    have h := hstepL 0
    simpa [ha0, hf1] using h
  have hL_pair : ∀ k : ℕ, P9414528194102394506.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      P9414528194102394506.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using ha0
      · simpa using ha1
    | succ k ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have heven : P9414528194102394506.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        have hf : P9414528194102394506.f1 ((2 * k + 1) + 1) = 3 := by
          have heq : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
          rw [heq]
          exact hf_even (k + 1)
        rw [hidx, hstepL (2 * k + 1), hf, ih_odd]
        push_cast
        ring
      have hodd : P9414528194102394506.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [hstepL (2 * (k + 1)), heven, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hR0 : A047276.P16660168488954150378.a 0 = 2 := by
    have hlt : (0 : ℕ) < ([2] : List ℤ).length := by simp
    unfold A047276.P16660168488954150378.a
    rw [SequenceMachineLib.rec_of_lt _ _ hlt] <;> simp
  have hRstep : ∀ m : ℕ, A047276.P16660168488954150378.a (m + 1) =
      7 * (m : ℤ) + 8 - A047276.P16660168488954150378.a m := by
    intro m
    have hle : ([2] : List ℤ).length ≤ m + 1 := by simp
    unfold A047276.P16660168488954150378.a
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp <;> push_cast <;> ring
  have hR1 : A047276.P16660168488954150378.a 1 = 6 := by
    have h := hRstep 0
    simpa [hR0] using h
  have hR_pair : ∀ k : ℕ, A047276.P16660168488954150378.a (2 * k) =
      7 * (k : ℤ) + 2 ∧
      A047276.P16660168488954150378.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hR0
      · simpa using hR1
    | succ k ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have heven : A047276.P16660168488954150378.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hidx, hRstep (2 * k + 1), ih_odd]
        push_cast
        ring
      have hodd : A047276.P16660168488954150378.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [hRstep (2 * (k + 1)), heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  intro n
  have hRhs : A047276 (n + 1) =
      A047276.P16660168488954150378.a n := by
    simp [A047276]
  rw [hRhs]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn, (hL_pair k).1, (hR_pair k).1]
  · rw [hk, (hL_pair k).2, (hR_pair k).2]
