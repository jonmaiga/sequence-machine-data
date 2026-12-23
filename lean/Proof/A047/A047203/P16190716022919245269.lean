import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+5]` with `a(0)=1` -/
theorem A047203.P16190716022919245269.correct : A047203.P16190716022919245269.Spec := by
  classical
  have hf1_zero : P16190716022919245269.f1 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1] : List ℕ) (fun n f => f (n - 1) + 5) (n := 0) (by simp)
    unfold P16190716022919245269.f1
    rw [h0]
    simp
  have hf1_step : ∀ n, P16190716022919245269.f1 (n + 1) = P16190716022919245269.f1 n + 5 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([1] : List ℕ) (fun n f => f (n - 1) + 5) (n := n + 1) (by simp)
    unfold P16190716022919245269.f1
    rw [hrec]
    simp
  have hf1 : ∀ n, P16190716022919245269.f1 n = 5 * n + 1 := by
    intro n
    induction n with
    | zero => rw [hf1_zero]
    | succ n ih =>
      rw [hf1_step n, ih]
      ring
  have hp_g : ∀ n, ∀ j, P16190716022919245269.f1 j ≠ n + (n + 3) / 4 := by
    intro n j hj
    rw [hf1] at hj
    omega
  have hnot1 : ∀ x, x % 5 = 1 → ¬ ∀ j, P16190716022919245269.f1 j ≠ x := by
    intro x hx h
    apply h (x / 5)
    rw [hf1]
    omega
  have hcount : ∀ n, Nat.count (fun x => ∀ j, P16190716022919245269.f1 j ≠ x) (n + (n + 3) / 4) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiff : (n + 1 + ((n + 1) + 3) / 4) = (n + (n + 3) / 4) + 1 ∨
          (n + 1 + ((n + 1) + 3) / 4) = (n + (n + 3) / 4) + 2 := by omega
      rcases hdiff with h | h
      · simp [h, Nat.count_succ, hp_g n, ih]
      · have hmod : ((n + (n + 3) / 4) + 1) % 5 = 1 := by omega
        simp [h, show (n + (n + 3) / 4) + 2 = ((n + (n + 3) / 4) + 1) + 1 by omega,
          Nat.count_succ, hp_g n, hnot1 _ hmod, ih]
  have ha_eq : ∀ n, P16190716022919245269.a n = n + (n + 3) / 4 := by
    intro n
    unfold P16190716022919245269.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    have hnth : Nat.nth (fun x => ∀ j, P16190716022919245269.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, P16190716022919245269.f1 j ≠ x) (n + (n + 3) / 4)) =
        n + (n + 3) / 4 := by
      apply Nat.nth_count
      exact hp_g n
    rw [hcount n] at hnth
    exact hnth
  have hb0 : P9378854928714187791.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    unfold P9378854928714187791.a
    rw [h0]
    simp
  have hb1 : P9378854928714187791.a 1 = 2 := by
    have h1 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    unfold P9378854928714187791.a
    rw [h1]
    simp
  have hb2 : P9378854928714187791.a 2 = 3 := by
    have h2 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    unfold P9378854928714187791.a
    rw [h2]
    simp
  have hb3 : P9378854928714187791.a 3 = 4 := by
    have h3 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    unfold P9378854928714187791.a
    rw [h3]
    simp
  have hb4 : P9378854928714187791.a 4 = 5 := by
    have h4 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    unfold P9378854928714187791.a
    rw [h4]
    simp
  have hb_step : ∀ n, P9378854928714187791.a (n + 5) =
      P9378854928714187791.a (n + 4) + P9378854928714187791.a (n + 1) - P9378854928714187791.a n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n + 5) (by simp)
    unfold P9378854928714187791.a
    rw [hrec]
    simp only [show n + 5 - 1 = n + 4 by omega, show n + 5 - 4 = n + 1 by omega,
      show n + 5 - 5 = n by omega, if_pos (show n + 4 < n + 5 by omega),
      if_pos (show n + 1 < n + 5 by omega), if_pos (show n < n + 5 by omega)]
  have hB : ∀ n, P9378854928714187791.a n = ((n + (n + 3) / 4 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn5
        subst hk
        rw [show 5 + k = k + 5 by omega, hb_step k, ih (k + 4) (by omega),
          ih (k + 1) (by omega), ih k (by omega)]
        omega
  intro n
  unfold A047203
  rw [show n + 1 - 1 = n by omega, ha_eq n, hB n]
