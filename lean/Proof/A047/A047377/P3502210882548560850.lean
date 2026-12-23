import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1, a(4)=2` -/
theorem A047377.P3502210882548560850.correct : A047377.P3502210882548560850.Spec := by
  have hf0 : P3502210882548560850.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 0) (by norm_num)
    exact h
  have hf1 : P3502210882548560850.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 1) (by norm_num)
    exact h
  have hf2 : P3502210882548560850.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 2) (by norm_num)
    exact h
  have hf3 : P3502210882548560850.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 3) (by norm_num)
    exact h
  have hf4 : P3502210882548560850.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 4) (by norm_num)
    exact h
  have hf_ge : ∀ k, 5 ≤ k → P3502210882548560850.f1 k = P3502210882548560850.f1 (k - 4) := by
    intro k hk
    show SequenceMachineLib.rec [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) k =
      SequenceMachineLib.rec [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (k - 4)
    rw [SequenceMachineLib.rec_of_le _ _ hk]
    simp [show k - 4 < k by omega]
  have hblock : ∀ k, P3502210882548560850.f1 (k + 1) + P3502210882548560850.f1 (k + 2) +
      P3502210882548560850.f1 (k + 3) + P3502210882548560850.f1 (k + 4) = 7 := by
    intro k
    induction k with
    | zero =>
      show P3502210882548560850.f1 1 + P3502210882548560850.f1 2 +
        P3502210882548560850.f1 3 + P3502210882548560850.f1 4 = 7
      rw [hf1, hf2, hf3, hf4]
    | succ k ih =>
      have hs : P3502210882548560850.f1 (k + 5) = P3502210882548560850.f1 (k + 1) := by
        have h := hf_ge (k + 5) (by omega)
        rwa [show k + 5 - 4 = k + 1 by omega] at h
      show P3502210882548560850.f1 (k + 2) + P3502210882548560850.f1 (k + 3) +
        P3502210882548560850.f1 (k + 4) + P3502210882548560850.f1 (k + 5) = 7
      omega
  have hL : ∀ n, P3502210882548560850.a n =
      ∑ j ∈ Finset.range (n + 1), P3502210882548560850.f1 j := fun n => rfl
  have hstep : ∀ k, P3502210882548560850.a (k + 1) =
      P3502210882548560850.a k + P3502210882548560850.f1 (k + 1) := by
    intro k
    rw [hL (k + 1), hL k, Finset.sum_range_succ]
  have key : ∀ n, (P3502210882548560850.a n : ℤ) =
      (n + 1 : ℤ) + ⌊(n : ℚ) / 2⌋ + ⌊((n : ℤ) - 2 : ℚ) / 4⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have ha0 : P3502210882548560850.a 0 = 0 := by
            rw [hL 0]
            simp [Finset.sum_range_succ, hf0]
          rw [ha0]
          norm_num
        · have ha1 : P3502210882548560850.a 1 = 1 := by
            rw [hL 1]
            simp [Finset.sum_range_succ, hf0, hf1]
          rw [ha1]
          norm_num
        · have ha2 : P3502210882548560850.a 2 = 4 := by
            rw [hL 2]
            simp [Finset.sum_range_succ, hf0, hf1, hf2]
          rw [ha2]
          norm_num
        · have ha3 : P3502210882548560850.a 3 = 5 := by
            rw [hL 3]
            simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
          rw [ha3]
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih1 : (P3502210882548560850.a m : ℤ) =
            (m + 1 : ℤ) + ⌊(m : ℚ) / 2⌋ + ⌊((m : ℤ) - 2 : ℚ) / 4⌋ :=
          ih m (by omega)
        have e1 : P3502210882548560850.a (m + 4) =
            P3502210882548560850.a (m + 3) + P3502210882548560850.f1 (m + 4) :=
          hstep (m + 3)
        have e2 : P3502210882548560850.a (m + 3) =
            P3502210882548560850.a (m + 2) + P3502210882548560850.f1 (m + 3) :=
          hstep (m + 2)
        have e3 : P3502210882548560850.a (m + 2) =
            P3502210882548560850.a (m + 1) + P3502210882548560850.f1 (m + 2) :=
          hstep (m + 1)
        have e4 : P3502210882548560850.a (m + 1) =
            P3502210882548560850.a m + P3502210882548560850.f1 (m + 1) :=
          hstep m
        have hb := hblock m
        have hLexp : P3502210882548560850.a (m + 4) = P3502210882548560850.a m + 7 := by
          omega
        have hcast : (P3502210882548560850.a (m + 4) : ℤ) =
            (P3502210882548560850.a m : ℤ) + 7 := by
          rw [hLexp]
          push_cast
          ring
        have hfloor1 : ⌊(((m + 4 : ℕ) : ℚ)) / 2⌋ = ⌊(m : ℚ) / 2⌋ + 1 + 1 := by
          have heq : (((m + 4 : ℕ) : ℚ)) / 2 = ((m : ℚ) / 2) + 1 + 1 := by
            push_cast
            ring
          rw [heq, Int.floor_add_one, Int.floor_add_one]
        have hfloor2 : ⌊(((m + 4 : ℕ) : ℤ) - 2 : ℚ) / 4⌋ =
            ⌊((m : ℤ) - 2 : ℚ) / 4⌋ + 1 := by
          have heq : (((m + 4 : ℕ) : ℤ) - 2 : ℚ) / 4 =
              (((m : ℤ) - 2 : ℚ) / 4) + 1 := by
            push_cast
            ring
          rw [heq, Int.floor_add_one]
        rw [hcast, ih1, hfloor1, hfloor2]
        push_cast
        ring
  intro n
  rw [key n]
  simp [A047377, A047377.P13747638712742402340.a]
