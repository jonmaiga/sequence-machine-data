import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=1, a(4)=1` -/
theorem A047328.P8753022567630716782.correct : A047328.P8753022567630716782.Spec := by
  have hf0 : P8753022567630716782.f1 0 = 0 := by
    unfold P8753022567630716782.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P8753022567630716782.f1 1 = 3 := by
    unfold P8753022567630716782.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P8753022567630716782.f1 2 = 2 := by
    unfold P8753022567630716782.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf3 : P8753022567630716782.f1 3 = 1 := by
    unfold P8753022567630716782.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf4 : P8753022567630716782.f1 4 = 1 := by
    unfold P8753022567630716782.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ n : ℕ, 5 ≤ n →
      P8753022567630716782.f1 n = Nat.gcd 6 (P8753022567630716782.f1 (n - 4)) := by
    intro n hn
    unfold P8753022567630716782.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 4 < n by omega]
  have hb0 : A047328.P9193013736749707495.a 0 = 0 := by
    unfold A047328.P9193013736749707495.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb1 : A047328.P9193013736749707495.a 1 = 3 := by
    unfold A047328.P9193013736749707495.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb2 : A047328.P9193013736749707495.a 2 = 5 := by
    unfold A047328.P9193013736749707495.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb3 : A047328.P9193013736749707495.a 3 = 6 := by
    unfold A047328.P9193013736749707495.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb4 : A047328.P9193013736749707495.a 4 = 7 := by
    unfold A047328.P9193013736749707495.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hb_step : ∀ n : ℕ, 5 ≤ n →
      A047328.P9193013736749707495.a n =
        A047328.P9193013736749707495.a (n - 1) +
        A047328.P9193013736749707495.a (n - 4) -
        A047328.P9193013736749707495.a (n - 5) := by
    intro n hn
    unfold A047328.P9193013736749707495.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hsum_succ : ∀ m : ℕ, P8753022567630716782.a (m + 1) =
      P8753022567630716782.a m + P8753022567630716782.f1 (m + 1) := by
    intro m
    simp only [P8753022567630716782.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha0 : P8753022567630716782.a 0 = 0 := by
    simp [P8753022567630716782.a, SequenceMachineLib.memo_apply, hf0]
  have ha1 : P8753022567630716782.a 1 = 3 := by
    simpa [ha0, hf1] using hsum_succ 0
  have ha2 : P8753022567630716782.a 2 = 5 := by
    simpa [ha1, hf2] using hsum_succ 1
  have ha3 : P8753022567630716782.a 3 = 6 := by
    simpa [ha2, hf3] using hsum_succ 2
  have ha4 : P8753022567630716782.a 4 = 7 := by
    simpa [ha3, hf4] using hsum_succ 3
  have hmain : ∀ n : ℕ, (P8753022567630716782.a n : ℤ) =
      A047328.P9193013736749707495.a n ∧
      (1 ≤ n → P8753022567630716782.f1 n ∣ 6) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;>
        simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, hf0, hf1, hf2, hf3, hf4] <;>
        norm_num
    · push_neg at hn
      have hdiv : P8753022567630716782.f1 (n - 4) ∣ 6 :=
        (ih (n - 4) (by omega)).2 (by omega)
      have hgcd : Nat.gcd 6 (P8753022567630716782.f1 (n - 4)) =
          P8753022567630716782.f1 (n - 4) := by
        rw [Nat.gcd_comm]
        exact Nat.gcd_eq_left_iff_dvd.mpr hdiv
      have hf_eq : P8753022567630716782.f1 n = P8753022567630716782.f1 (n - 4) := by
        rw [hf_step n (by omega), hgcd]
      refine ⟨?_, ?_⟩
      · rw [hb_step n (by omega),
          ← (ih (n - 1) (by omega)).1,
          ← (ih (n - 4) (by omega)).1,
          ← (ih (n - 5) (by omega)).1]
        have hn1 : P8753022567630716782.a n =
            P8753022567630716782.a (n - 1) + P8753022567630716782.f1 n := by
          have h := hsum_succ (n - 1)
          rw [show n - 1 + 1 = n by omega] at h
          exact h
        have hn4 : P8753022567630716782.a (n - 4) =
            P8753022567630716782.a (n - 5) + P8753022567630716782.f1 (n - 4) := by
          have h := hsum_succ (n - 5)
          rw [show n - 5 + 1 = n - 4 by omega] at h
          exact h
        rw [hn1, hn4, hf_eq]
        push_cast
        ring
      · intro _
        rw [hf_eq]
        exact hdiv
  intro n
  rw [(hmain n).1]
  simp only [A047328, Nat.add_sub_cancel]
