import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2^dr(1-n))%7]` -/
theorem A047370.P9093970288813383368.correct : A047370.P9093970288813383368.Spec := by
  unfold P9093970288813383368.Spec
  have hf0 : P9093970288813383368.f1 0 = 2 := by decide
  have hf1 : P9093970288813383368.f1 1 = 1 := by decide
  have hf2 : P9093970288813383368.f1 2 = 2 := by decide
  have hf3 : P9093970288813383368.f1 3 = 4 := by decide
  have hdr : ∀ k : ℕ, 2 ≤ k →
      SequenceMachineLib.digitalRoot (1 - (k : ℤ)) = 1 + (k - 2) % 9 := by
    intro k hk
    have hne : (1 - (k : ℤ)) ≠ 0 := by omega
    have habs : (1 - (k : ℤ)).natAbs = k - 1 := by omega
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne, habs, show k - 1 - 1 = k - 2 by omega]
  have hf_eq : ∀ k : ℕ, 2 ≤ k →
      P9093970288813383368.f1 k = 2 ^ (1 + (k - 2) % 9) % 7 := by
    intro k hk
    unfold P9093970288813383368.f1
    simp only [SequenceMachineLib.memo_apply]
    rw [hdr k hk]
  have hf_per : ∀ m : ℕ, 1 ≤ m →
      P9093970288813383368.f1 (m + 3) = P9093970288813383368.f1 m := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      decide
    · have hm2 : 2 ≤ m := by omega
      rw [hf_eq (m + 3) (by omega), hf_eq m hm2]
      rcases (by omega : m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 6 ∨ m % 9 = 7 ∨ m % 9 = 8) with h | h | h | h | h | h | h | h | h
      · have e1 : (m - 2) % 9 = 7 := by omega
        have e2 : (m + 3 - 2) % 9 = 1 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 8 := by omega
        have e2 : (m + 3 - 2) % 9 = 2 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 0 := by omega
        have e2 : (m + 3 - 2) % 9 = 3 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 1 := by omega
        have e2 : (m + 3 - 2) % 9 = 4 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 2 := by omega
        have e2 : (m + 3 - 2) % 9 = 5 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 3 := by omega
        have e2 : (m + 3 - 2) % 9 = 6 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 4 := by omega
        have e2 : (m + 3 - 2) % 9 = 7 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 5 := by omega
        have e2 : (m + 3 - 2) % 9 = 8 := by omega
        rw [e2, e1]
        decide
      · have e1 : (m - 2) % 9 = 6 := by omega
        have e2 : (m + 3 - 2) % 9 = 0 := by omega
        rw [e2, e1]
        decide
  have hsum : ∀ k : ℕ, 1 ≤ k →
      P9093970288813383368.a k = P9093970288813383368.a (k - 1) + P9093970288813383368.f1 k := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show P9093970288813383368.a (k' + 1) = P9093970288813383368.a k' + P9093970288813383368.f1 (k' + 1)
    unfold P9093970288813383368.a
    simp only [SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P9093970288813383368.a 0 = 2 := by
    simp [P9093970288813383368.a, hf0]
  have ha1 : P9093970288813383368.a 1 = 3 := by
    simp [P9093970288813383368.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P9093970288813383368.a 2 = 5 := by
    simp [P9093970288813383368.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P9093970288813383368.a 3 = 9 := by
    simp [P9093970288813383368.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hb0 : A047370.P11008166849489389461.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    unfold A047370.P11008166849489389461.a
    exact h
  have hb1 : A047370.P11008166849489389461.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    unfold A047370.P11008166849489389461.a
    exact h
  have hb2 : A047370.P11008166849489389461.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    unfold A047370.P11008166849489389461.a
    exact h
  have hb3 : A047370.P11008166849489389461.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    unfold A047370.P11008166849489389461.a
    exact h
  have hrec : ∀ n : ℕ, 4 ≤ n →
      A047370.P11008166849489389461.a n =
        A047370.P11008166849489389461.a (n - 1) +
        A047370.P11008166849489389461.a (n - 3) -
        A047370.P11008166849489389461.a (n - 4) := by
    intro n hn4
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp only [List.length_cons, List.length_nil]; omega)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    unfold A047370.P11008166849489389461.a
    rw [h]
    dsimp only
    rw [if_pos h1, if_pos h3, if_pos h4]
  have key : ∀ n : ℕ, (P9093970288813383368.a n : ℤ) =
      A047370.P11008166849489389461.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · rw [ha0, hb0]; norm_num
      · rw [ha1, hb1]; norm_num
      · rw [ha2, hb2]; norm_num
      · rw [ha3, hb3]; norm_num
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have e1 : (P9093970288813383368.a n : ℤ) =
          (P9093970288813383368.a (n - 1) : ℤ) + (P9093970288813383368.f1 n : ℤ) := by
        exact_mod_cast hsum n (by omega)
      have e3 : (P9093970288813383368.a (n - 3) : ℤ) =
          (P9093970288813383368.a (n - 4) : ℤ) + (P9093970288813383368.f1 (n - 3) : ℤ) := by
        exact_mod_cast hsum (n - 3) (by omega)
      have ef : P9093970288813383368.f1 n = P9093970288813383368.f1 (n - 3) := by
        have h := hf_per (n - 3) (by omega)
        rwa [show n - 3 + 3 = n by omega] at h
      rw [hrec n hn4, ← ih1, ← ih3, ← ih4, e1, e3, ef]
      ring
  intro n
  rw [key n]
  unfold A047370
  rw [show n + 1 - 1 = n by omega]
