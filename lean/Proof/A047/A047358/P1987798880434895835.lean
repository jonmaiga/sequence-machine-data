import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2-A047374(n+1))` -/
theorem A047358.P1987798880434895835.correct : A047358.P1987798880434895835.Spec := by
  intro n
  have hd1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := rfl
  have hd3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hn1 : ([4, 1, 2] : List ℤ).getD 1 0 = 1 := rfl
  have hn2 : ([4, 1, 2] : List ℤ).getD 2 0 = 2 := rfl
  have hn3 : ([4, 1, 2] : List ℤ).getD 3 0 = 0 := rfl
  have hO0 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 0 = 4 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hO1 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn1, hd1, hO0]
  have hO2 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 2 = 11 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn2, hd1, hd2, hO0, hO1]
  have hO3 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 3 = 12 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hn3, hd1, hd2, hd3, hO0, hO1, hO2]
  have hCeq : ∀ m, A047374.P4917687810506494208.a m =
      SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] m := by
    intro m
    rfl
  have hC0 : A047374.P4917687810506494208.a 0 = 4 := by
    rw [hCeq]
    exact hO0
  have hC1 : A047374.P4917687810506494208.a 1 = 5 := by
    rw [hCeq]
    exact hO1
  have hC2 : A047374.P4917687810506494208.a 2 = 11 := by
    rw [hCeq]
    exact hO2
  have hC3 : A047374.P4917687810506494208.a 3 = 12 := by
    rw [hCeq]
    exact hO3
  have hCrec : ∀ m, 3 ≤ m → A047374.P4917687810506494208.a m =
      A047374.P4917687810506494208.a (m - 1) +
        A047374.P4917687810506494208.a (m - 2) -
        A047374.P4917687810506494208.a (m - 3) := by
    intro m hm
    have hlag := SequenceMachineLib.ogf_eq_lags [4, 1, 2] [1, -1, -1, 1] m
      (by show 3 ≤ m; omega) (by show 4 ≤ m + 1; omega)
    simp only [← hCeq] at hlag
    simp [Finset.sum_range_succ, hd1, hd2, hd3] at hlag
    linarith
  have hCpair : ∀ k, A047374.P4917687810506494208.a (2 * k) = 7 * (k : ℤ) + 4 ∧
      A047374.P4917687810506494208.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k0
    refine Nat.strong_induction_on k0 ?_
    intro k ih
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · refine ⟨?_, ?_⟩
      · simpa using hC0
      · simpa using hC1
    · refine ⟨?_, ?_⟩
      · simpa using hC2
      · simpa using hC3
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      obtain ⟨ih1e, ih1o⟩ := ih (m + 1) (by omega)
      obtain ⟨ih0e, ih0o⟩ := ih m (by omega)
      have heven : A047374.P4917687810506494208.a (2 * (m + 2)) =
          7 * ((m + 2 : ℕ) : ℤ) + 4 := by
        have hr := hCrec (2 * (m + 2)) (by omega)
        have e1 : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
        have e2 : 2 * (m + 2) - 2 = 2 * (m + 1) := by omega
        have e3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
        rw [e1, e2, e3, ih1o, ih1e, ih0o] at hr
        rw [hr]
        push_cast
        ring
      have hodd : A047374.P4917687810506494208.a (2 * (m + 2) + 1) =
          7 * ((m + 2 : ℕ) : ℤ) + 5 := by
        have hr := hCrec (2 * (m + 2) + 1) (by omega)
        have e1 : 2 * (m + 2) + 1 - 1 = 2 * (m + 2) := by omega
        have e2 : 2 * (m + 2) + 1 - 2 = 2 * (m + 1) + 1 := by omega
        have e3 : 2 * (m + 2) + 1 - 3 = 2 * (m + 1) := by omega
        rw [e1, e2, e3, heven, ih1o, ih1e] at hr
        rw [hr]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hB0 : A047358.P8198623027972847726.a 0 = 2 := by
    show SequenceMachineLib.rec [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) 0 = 2
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)] <;> rfl
  have hBsucc : ∀ m, A047358.P8198623027972847726.a (m + 1) =
      7 * (m : ℤ) + 5 - A047358.P8198623027972847726.a m := by
    intro m
    show SequenceMachineLib.rec [2]
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (m + 1) =
      7 * (m : ℤ) + 5 - SequenceMachineLib.rec [2]
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) m
    rw [SequenceMachineLib.rec_of_le _ _
      (show ([2] : List ℤ).length ≤ m + 1 by simp)]
    simp <;> push_cast <;> ring
  have hBpair : ∀ k, A047358.P8198623027972847726.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      A047358.P8198623027972847726.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hB0
      · simpa [hB0] using hBsucc 0
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have heven : A047358.P8198623027972847726.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hBsucc (2 * k + 1), ih2]
        push_cast
        ring
      have hodd : A047358.P8198623027972847726.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have e : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by ring
        rw [e, hBsucc (2 * (k + 1)), heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hP : ∀ m, P1987798880434895835.a m = |(2 : ℤ) - A047374 (m + 1)| := by
    intro m
    rfl
  have h374 : ∀ m, A047374 (m + 1) = A047374.P4917687810506494208.a m := by
    intro m
    rfl
  have h358 : ∀ m, A047358 (m + 1) = A047358.P8198623027972847726.a m := by
    intro m
    rfl
  rw [hP n, h374 n, h358 n]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have e : n = 2 * k := by omega
    rw [e, (hCpair k).1, (hBpair k).1,
      show (2 : ℤ) - (7 * (k : ℤ) + 4) = -(7 * (k : ℤ) + 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  · obtain ⟨k, hk⟩ := hn
    rw [hk, (hCpair k).2, (hBpair k).2,
      show (2 : ℤ) - (7 * (k : ℤ) + 5) = -(7 * (k : ℤ) + 3) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
