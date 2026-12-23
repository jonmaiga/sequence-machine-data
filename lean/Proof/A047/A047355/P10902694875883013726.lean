import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n+2+n)/7]` -/
theorem A047355.P10902694875883013726.correct : A047355.P10902694875883013726.Spec := by
  intro n
  have ha0 : P9536349142779926897.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 3] (fun n a => a (n - 2) + 7) 0 = 0
    rw [SequenceMachineLib.rec_of_lt [0, 3] (fun n a => a (n - 2) + 7) (show 0 < [0, 3].length by decide)]
    rfl
  have ha1 : P9536349142779926897.a 1 = 3 := by
    show SequenceMachineLib.rec [0, 3] (fun n a => a (n - 2) + 7) 1 = 3
    rw [SequenceMachineLib.rec_of_lt [0, 3] (fun n a => a (n - 2) + 7) (show 1 < [0, 3].length by decide)]
    rfl
  have hrec : ∀ m : ℕ, 2 ≤ m → P9536349142779926897.a m =
      P9536349142779926897.a (m - 2) + 7 := by
    intro m hm
    have hlen : [0, 3].length ≤ m := by simpa using hm
    show SequenceMachineLib.rec [0, 3] (fun n a => a (n - 2) + 7) m =
      SequenceMachineLib.rec [0, 3] (fun n a => a (n - 2) + 7) (m - 2) + 7
    rw [SequenceMachineLib.rec_of_le [0, 3] (fun n a => a (n - 2) + 7) hlen]
    simp [show m - 2 < m by omega]
  have hform : ∀ k : ℕ, P9536349142779926897.a (2 * k) = 7 * k ∧
      P9536349142779926897.a (2 * k + 1) = 7 * k + 3 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using ha0, by simpa using ha1⟩
    | succ k ih =>
      constructor
      · have h := hrec (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [e, ih.1] at h
        rw [h]; ring
      · have h := hrec (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        rw [e, ih.2] at h
        rw [h]; ring
  set c := P9536349142779926897.a n with hcdef
  have hf : ∀ j : ℕ, P10902694875883013726.f1 j = ((j : ℚ) + 2 + (j : ℚ)) / 7 := by
    intro j
    simp [P10902694875883013726.f1]
  have hmain : ((n : ℚ) < P10902694875883013726.f1 c) ∧
      ∀ j : ℕ, j < c → ¬ ((n : ℚ) < P10902694875883013726.f1 j) := by
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨k, hk⟩ := hev
      have hn2 : n = 2 * k := by rw [hk]; ring
      have hc : c = 7 * k := by
        rw [hcdef, hn2]
        exact (hform k).1
      constructor
      · rw [hf c, hc, hn2]
        push_cast
        linarith
      · intro j hj hjp
        rw [hf j, hn2] at hjp
        have hjq : (j : ℚ) + 1 ≤ 7 * (k : ℚ) := by
          have hnat : j + 1 ≤ 7 * k := by rw [hc] at hj; omega
          exact_mod_cast hnat
        push_cast at hjp
        linarith
    · obtain ⟨k, hk⟩ := hodd
      have hc : c = 7 * k + 3 := by
        rw [hcdef, hk]
        exact (hform k).2
      constructor
      · rw [hf c, hc, hk]
        push_cast
        linarith
      · intro j hj hjp
        rw [hf j, hk] at hjp
        have hjq : (j : ℚ) + 1 ≤ 7 * (k : ℚ) + 3 := by
          have hnat : j + 1 ≤ 7 * k + 3 := by rw [hc] at hj; omega
          exact_mod_cast hnat
        push_cast at hjp
        linarith
  have hcount : Nat.count (fun j => (n : ℚ) < P10902694875883013726.f1 j) c = 0 := by
    have hfilter : Finset.filter (fun j => (n : ℚ) < P10902694875883013726.f1 j)
        (Finset.range c) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact hmain.2 j hj.1 hj.2
    rw [Nat.count_eq_card_filter_range, hfilter, Finset.card_empty]
  have hnth : Nat.nth (fun j => (n : ℚ) < P10902694875883013726.f1 j) 0 = c := by
    have key : Nat.nth (fun j => (n : ℚ) < P10902694875883013726.f1 j)
        (Nat.count (fun j => (n : ℚ) < P10902694875883013726.f1 j) c) = c := by
      first
        | exact Nat.nth_count hmain.1
        | exact Nat.nth_count_eq_self hmain.1
        | simp [hmain.1]
        | exact?
    rw [hcount] at key
    exact key
  have ha : P10902694875883013726.a n = c := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P10902694875883013726.f1 j) 0 = c
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  simp only [A047355, Nat.add_sub_cancel, ← hcdef]
