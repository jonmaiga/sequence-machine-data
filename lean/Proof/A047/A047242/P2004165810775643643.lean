import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047242.P2004165810775643643.correct : A047242.P2004165810775643643.Spec := by
  have hf0 : P2004165810775643643.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3] (fun n f1 => f1 (n - 3)) (n := 0) (by norm_num)
    exact h
  have hf1 : P2004165810775643643.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3] (fun n f1 => f1 (n - 3)) (n := 1) (by norm_num)
    exact h
  have hf2 : P2004165810775643643.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3] (fun n f1 => f1 (n - 3)) (n := 2) (by norm_num)
    exact h
  have hf3 : P2004165810775643643.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3] (fun n f1 => f1 (n - 3)) (n := 3) (by norm_num)
    exact h
  have hf_ge : ∀ k, 4 ≤ k → P2004165810775643643.f1 k = P2004165810775643643.f1 (k - 3) := by
    intro k hk
    show SequenceMachineLib.rec [0, 1, 2, 3] (fun n f1 => f1 (n - 3)) k =
      SequenceMachineLib.rec [0, 1, 2, 3] (fun n f1 => f1 (n - 3)) (k - 3)
    rw [SequenceMachineLib.rec_of_le _ _ hk]
    simp [show k - 3 < k by omega]
  have hf4 : P2004165810775643643.f1 4 = 1 := by
    have h := hf_ge 4 (by norm_num)
    rw [show (4 : ℕ) - 3 = 1 by norm_num, hf1] at h
    exact h
  have hf5 : P2004165810775643643.f1 5 = 2 := by
    have h := hf_ge 5 (by norm_num)
    rw [show (5 : ℕ) - 3 = 2 by norm_num, hf2] at h
    exact h
  have htriple : ∀ m, P2004165810775643643.f1 (m + 1) + P2004165810775643643.f1 (m + 2) +
      P2004165810775643643.f1 (m + 3) = 6 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 3
      · interval_cases m
        · show P2004165810775643643.f1 1 + P2004165810775643643.f1 2 + P2004165810775643643.f1 3 = 6
          rw [hf1, hf2, hf3]
        · show P2004165810775643643.f1 2 + P2004165810775643643.f1 3 + P2004165810775643643.f1 4 = 6
          rw [hf2, hf3, hf4]
        · show P2004165810775643643.f1 3 + P2004165810775643643.f1 4 + P2004165810775643643.f1 5 = 6
          rw [hf3, hf4, hf5]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
        have ih' := ih m' (by omega)
        have s1 : P2004165810775643643.f1 (m' + 3 + 1) = P2004165810775643643.f1 (m' + 1) := by
          have h := hf_ge (m' + 4) (by omega)
          rwa [show m' + 4 - 3 = m' + 1 by omega] at h
        have s2 : P2004165810775643643.f1 (m' + 3 + 2) = P2004165810775643643.f1 (m' + 2) := by
          have h := hf_ge (m' + 5) (by omega)
          rwa [show m' + 5 - 3 = m' + 2 by omega] at h
        have s3 : P2004165810775643643.f1 (m' + 3 + 3) = P2004165810775643643.f1 (m' + 3) := by
          have h := hf_ge (m' + 6) (by omega)
          rwa [show m' + 6 - 3 = m' + 3 by omega] at h
        rw [s1, s2, s3]
        omega
  have hL : ∀ n, P2004165810775643643.a n =
      ∑ j ∈ Finset.range (n + 1), P2004165810775643643.f1 j := fun n => rfl
  have hRHS : ∀ n, A047242 (n + 1) =
      (n : ℤ) + ⌊(n : ℚ) / 3⌋ + ⌊(2 * ((n : ℚ) + 1) - 2) / 3⌋ := by
    intro n
    simp [A047242, A047242.P3888921886104642664.a]
  have key : ∀ n, (P2004165810775643643.a n : ℤ) =
      (n : ℤ) + ⌊(n : ℚ) / 3⌋ + ⌊(2 * ((n : ℚ) + 1) - 2) / 3⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · have ha0 : P2004165810775643643.a 0 = 0 := by
            rw [hL 0]
            simp [Finset.sum_range_succ, hf0]
          rw [ha0]
          norm_num
        · have ha1 : P2004165810775643643.a 1 = 1 := by
            rw [hL 1]
            simp [Finset.sum_range_succ, hf0, hf1]
          rw [ha1]
          norm_num
        · have ha2 : P2004165810775643643.a 2 = 3 := by
            rw [hL 2]
            simp [Finset.sum_range_succ, hf0, hf1, hf2]
          rw [ha2]
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih1 : (P2004165810775643643.a m : ℤ) =
            (m : ℤ) + ⌊(m : ℚ) / 3⌋ + ⌊(2 * ((m : ℚ) + 1) - 2) / 3⌋ :=
          ih m (by omega)
        have hLexp : P2004165810775643643.a (m + 3) = P2004165810775643643.a m + 6 := by
          rw [hL (m + 3), hL m, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ]
          have ht := htriple m
          omega
        have hcast : (P2004165810775643643.a (m + 3) : ℤ) =
            (P2004165810775643643.a m : ℤ) + 6 := by
          rw [hLexp]
          push_cast
          ring
        have hfloor1 : ⌊((m + 3 : ℕ) : ℚ) / 3⌋ = ⌊(m : ℚ) / 3⌋ + 1 := by
          have heq : (((m + 3 : ℕ) : ℚ)) / 3 = (m : ℚ) / 3 + 1 := by
            push_cast
            ring
          rw [heq, Int.floor_add_one]
        have hfloor2 : ⌊(2 * (((m + 3 : ℕ) : ℚ) + 1) - 2) / 3⌋ =
            ⌊(2 * ((m : ℚ) + 1) - 2) / 3⌋ + 1 + 1 := by
          have heq : (2 * (((m + 3 : ℕ) : ℚ) + 1) - 2) / 3 =
              (2 * ((m : ℚ) + 1) - 2) / 3 + 1 + 1 := by
            push_cast
            ring
          rw [heq, Int.floor_add_one, Int.floor_add_one]
        rw [hcast, ih1, hfloor1, hfloor2]
        push_cast
        ring
  intro n
  rw [key n, hRHS n]
