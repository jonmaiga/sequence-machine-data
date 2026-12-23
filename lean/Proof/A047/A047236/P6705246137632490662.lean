import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%n]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047236.P6705246137632490662.correct : A047236.P6705246137632490662.Spec := by
  have hf0 : A047236.P6705246137632490662.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 3] (fun n f1 => f1 (n - 3) % n) (n := 0) (by simp)
    simpa [A047236.P6705246137632490662.f1] using h
  have hf1 : A047236.P6705246137632490662.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 3] (fun n f1 => f1 (n - 3) % n) (n := 1) (by simp)
    simpa [A047236.P6705246137632490662.f1] using h
  have hf2 : A047236.P6705246137632490662.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 3] (fun n f1 => f1 (n - 3) % n) (n := 2) (by simp)
    simpa [A047236.P6705246137632490662.f1] using h
  have hf3 : A047236.P6705246137632490662.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 3] (fun n f1 => f1 (n - 3) % n) (n := 3) (by simp)
    simpa [A047236.P6705246137632490662.f1] using h
  have hb0 : A047236.P292911758985986532.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047236.P292911758985986532.a] using h
  have hb1 : A047236.P292911758985986532.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047236.P292911758985986532.a] using h
  have hb2 : A047236.P292911758985986532.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047236.P292911758985986532.a] using h
  have hb3 : A047236.P292911758985986532.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047236.P292911758985986532.a] using h
  have hf_rec : ∀ k : ℕ, 4 ≤ k → A047236.P6705246137632490662.f1 k = A047236.P6705246137632490662.f1 (k - 3) % k := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 2, 3] (fun n f1 => f1 (n - 3) % n) (n := k) (by simpa using hk)
    simpa [A047236.P6705246137632490662.f1, show k - 3 < k by omega] using h
  have hb_rec : ∀ k : ℕ, 4 ≤ k → A047236.P292911758985986532.a k = A047236.P292911758985986532.a (k - 1) + A047236.P292911758985986532.a (k - 3) - A047236.P292911758985986532.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    simpa [A047236.P292911758985986532.a, show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega] using h
  have hf_bound : ∀ k : ℕ, A047236.P6705246137632490662.f1 k ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · push_neg at hk
        rw [hf_rec k hk]
        calc A047236.P6705246137632490662.f1 (k - 3) % k ≤ A047236.P6705246137632490662.f1 (k - 3) := Nat.mod_le _ _
          _ ≤ 3 := ih (k - 3) (by omega)
  have hf_step : ∀ k : ℕ, 4 ≤ k → A047236.P6705246137632490662.f1 k = A047236.P6705246137632490662.f1 (k - 3) := by
    intro k hk
    rw [hf_rec k hk, Nat.mod_eq_of_lt (by have hb := hf_bound (k - 3); omega)]
  have hSsucc : ∀ m : ℕ, A047236.P6705246137632490662.a (m + 1) = A047236.P6705246137632490662.a m + A047236.P6705246137632490662.f1 (m + 1) := by
    intro m
    simp only [A047236.P6705246137632490662.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hmain : ∀ n : ℕ, A047236.P292911758985986532.a n = (A047236.P6705246137632490662.a n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [A047236.P6705246137632490662.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · push_neg at hn
        rw [hb_rec n hn, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have e1 : A047236.P6705246137632490662.a n = A047236.P6705246137632490662.a (n - 1) + A047236.P6705246137632490662.f1 n := by
          have h := hSsucc (n - 1)
          simpa [show n - 1 + 1 = n by omega] using h
        have e2 : A047236.P6705246137632490662.a (n - 3) = A047236.P6705246137632490662.a (n - 4) + A047236.P6705246137632490662.f1 (n - 3) := by
          have h := hSsucc (n - 4)
          simpa [show n - 4 + 1 = n - 3 by omega] using h
        have efz : (A047236.P6705246137632490662.f1 n : ℤ) = (A047236.P6705246137632490662.f1 (n - 3) : ℤ) := by
          exact_mod_cast hf_step n hn
        have e1z : (A047236.P6705246137632490662.a n : ℤ) = (A047236.P6705246137632490662.a (n - 1) : ℤ) + (A047236.P6705246137632490662.f1 n : ℤ) := by
          exact_mod_cast e1
        have e2z : (A047236.P6705246137632490662.a (n - 3) : ℤ) = (A047236.P6705246137632490662.a (n - 4) : ℤ) + (A047236.P6705246137632490662.f1 (n - 3) : ℤ) := by
          exact_mod_cast e2
        rw [e1z, e2z, efz]
        ring
  intro n
  simpa [A047236] using (hmain n).symm
