import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(6*n)/3]` -/
theorem A047244.P7532101987433717994.correct : A047244.P7532101987433717994.Spec := by
  intro n
  have hf_0 : P7532101987433717994.f1 0 = 0 := by
    simp only [P7532101987433717994.f1, SequenceMachineLib.memo_apply]
    norm_num [SequenceMachineLib.digitalRoot]
  have hf_1 : P7532101987433717994.f1 1 = 2 := by
    simp only [P7532101987433717994.f1, SequenceMachineLib.memo_apply]
    norm_num [SequenceMachineLib.digitalRoot]
  have hf_2 : P7532101987433717994.f1 2 = 1 := by
    simp only [P7532101987433717994.f1, SequenceMachineLib.memo_apply]
    norm_num [SequenceMachineLib.digitalRoot]
  have hf_3 : P7532101987433717994.f1 3 = 3 := by
    simp only [P7532101987433717994.f1, SequenceMachineLib.memo_apply]
    norm_num [SequenceMachineLib.digitalRoot]
  have hfper : ∀ m : ℕ, 1 ≤ m → P7532101987433717994.f1 (m + 3) = P7532101987433717994.f1 m := by
    intro m hm
    simp only [P7532101987433717994.f1, SequenceMachineLib.memo_apply]
    have hmz : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hm3z : (1 : ℤ) ≤ ((m + 3 : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ m + 3 by omega)
    have hne1 : (6 : ℤ) * (m : ℤ) ≠ 0 := by omega
    have hne2 : (6 : ℤ) * ((m + 3 : ℕ) : ℤ) ≠ 0 := by omega
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne2, if_neg hne1]
    have ha1 : ((6 : ℤ) * (m : ℤ)).natAbs = 6 * m := by
      have e : (6 : ℤ) * (m : ℤ) = ((6 * m : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.natAbs_natCast]
    have ha2 : ((6 : ℤ) * ((m + 3 : ℕ) : ℤ)).natAbs = 6 * (m + 3) := by
      have e : (6 : ℤ) * ((m + 3 : ℕ) : ℤ) = ((6 * (m + 3) : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.natAbs_natCast]
    rw [ha1, ha2]
    have hmod : (6 * (m + 3) - 1) % 9 = (6 * m - 1) % 9 := by omega
    rw [hmod]
  have hsucc : ∀ t : ℕ, P7532101987433717994.a (t + 1) = P7532101987433717994.a t + P7532101987433717994.f1 (t + 1) := by
    intro t
    simp only [P7532101987433717994.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hs_0 : P7532101987433717994.a 0 = 0 := by
    simp only [P7532101987433717994.a, SequenceMachineLib.memo_apply]
    simp [hf_0]
  have hs_1 : P7532101987433717994.a 1 = 2 := by
    have h := hsucc 0
    rw [show (0 + 1 : ℕ) = 1 by norm_num, hs_0, hf_1] at h
    norm_num at h
    exact h
  have hs_2 : P7532101987433717994.a 2 = 3 := by
    have h := hsucc 1
    rw [show (1 + 1 : ℕ) = 2 by norm_num, hs_1, hf_2] at h
    norm_num at h
    exact h
  have hs_3 : P7532101987433717994.a 3 = 6 := by
    have h := hsucc 2
    rw [show (2 + 1 : ℕ) = 3 by norm_num, hs_2, hf_3] at h
    norm_num at h
    exact h
  have hb_0 : P6841592920032044211.a 0 = 0 := by
    simp only [P6841592920032044211.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by norm_num)
  have hb_1 : P6841592920032044211.a 1 = 2 := by
    simp only [P6841592920032044211.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by norm_num)
  have hb_2 : P6841592920032044211.a 2 = 3 := by
    simp only [P6841592920032044211.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by norm_num)
  have hb_3 : P6841592920032044211.a 3 = 6 := by
    simp only [P6841592920032044211.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by norm_num)
  have hbrecur : ∀ n : ℕ, 4 ≤ n → P6841592920032044211.a n = P6841592920032044211.a (n - 1) + P6841592920032044211.a (n - 3) - P6841592920032044211.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (seeds := [(0 : ℤ), 2, 3, 6]) (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simp only [P6841592920032044211.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have key : ∀ n : ℕ, P7532101987433717994.a n = (P6841592920032044211.a n : ℚ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hlt : n < 4
    · interval_cases n <;> simp [hs_0, hs_1, hs_2, hs_3, hb_0, hb_1, hb_2, hb_3]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
      have hbrec := hbrecur (k + 4) (by omega)
      rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega] at hbrec
      have hsrec : P7532101987433717994.a (k + 4) = P7532101987433717994.a (k + 3) + P7532101987433717994.a (k + 1) - P7532101987433717994.a k := by
        have h1 := hsucc (k + 3)
        have h2 := hsucc k
        have hp := hfper (k + 1) (by omega)
        rw [show k + 3 + 1 = k + 4 by omega] at h1
        rw [show k + 1 + 3 = k + 4 by omega] at hp
        linarith
      have ih3 := IH (k + 3) (by omega)
      have ih1 := IH (k + 1) (by omega)
      have ih0 := IH k (by omega)
      rw [hsrec, hbrec, ih3, ih1, ih0]
      push_cast
      ring
  have hA : A047244 (n + 1) = P6841592920032044211.a n := by simp [A047244]
  rw [hA]
  exact key n
