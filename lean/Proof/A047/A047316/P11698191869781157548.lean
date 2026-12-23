import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)!]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=1` -/
theorem A047316.P11698191869781157548.correct : A047316.P11698191869781157548.Spec := by
  intro n
  have hf0 : P11698191869781157548.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 5))) 0 (by decide)
    simpa [P11698191869781157548.f1] using h
  have hf1 : P11698191869781157548.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 5))) 1 (by decide)
    simpa [P11698191869781157548.f1] using h
  have hf2 : P11698191869781157548.f1 2 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 5))) 2 (by decide)
    simpa [P11698191869781157548.f1] using h
  have hf3 : P11698191869781157548.f1 3 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 5))) 3 (by decide)
    simpa [P11698191869781157548.f1] using h
  have hf4 : P11698191869781157548.f1 4 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 5))) 4 (by decide)
    simpa [P11698191869781157548.f1] using h
  have hf_rec : ∀ k : ℕ, 5 ≤ k →
      P11698191869781157548.f1 k =
        Nat.factorial (P11698191869781157548.f1 (k - 5)) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([0, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 5))) k (by simpa using hk)
    have hlt : k - 5 < k := by omega
    simpa [P11698191869781157548.f1, hlt] using h
  have hf5val : P11698191869781157548.f1 5 = 1 := by
    rw [hf_rec 5 (by norm_num)]
    simp [hf0]
  have hf_range : ∀ k : ℕ, 1 ≤ k →
      P11698191869781157548.f1 k = 1 ∨ P11698191869781157548.f1 k = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk5 : k < 5
      · interval_cases k <;> simp [hf1, hf2, hf3, hf4]
      · have hk5' : 5 ≤ k := by omega
        rw [hf_rec k hk5']
        by_cases hm0 : k - 5 = 0
        · have h0 : P11698191869781157548.f1 (k - 5) = 0 := by
            rw [hm0]
            exact hf0
          rw [h0]
          decide
        · have hmpos : 1 ≤ k - 5 := by omega
          rcases ih (k - 5) (by omega) hmpos with h | h <;> rw [h] <;> decide
  have hf_period : ∀ m : ℕ, 6 ≤ m →
      P11698191869781157548.f1 m = P11698191869781157548.f1 (m - 5) := by
    intro m hm
    rw [hf_rec m (by omega)]
    rcases hf_range (m - 5) (by omega) with h | h <;> rw [h] <;> decide
  have ha_diff : ∀ m : ℕ, 1 ≤ m →
      (P11698191869781157548.a m : ℤ) =
        (P11698191869781157548.a (m - 1) : ℤ) +
          (P11698191869781157548.f1 m : ℤ) := by
    intro m hm
    have hnat : P11698191869781157548.a m =
        P11698191869781157548.a (m - 1) + P11698191869781157548.f1 m := by
      simp only [P11698191869781157548.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ]
      have e : (m - 1) + 1 = m := by omega
      rw [e]
    exact_mod_cast hnat
  have hb0 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, List.getD]
  have hb1 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    have h := SequenceMachineLib.ogf_succ [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 0
    simpa [Finset.sum_range_succ, List.getD, hb0] using h
  have hb2 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    have h := SequenceMachineLib.ogf_succ [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 1
    simpa [Finset.sum_range_succ, List.getD, hb0, hb1] using h
  have hb3 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    have h := SequenceMachineLib.ogf_succ [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 2
    simpa [Finset.sum_range_succ, List.getD, hb0, hb1, hb2] using h
  have hb4 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    have h := SequenceMachineLib.ogf_succ [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 3
    simpa [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3] using h
  have hb5 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    have h := SequenceMachineLib.ogf_succ [0, 2, 2, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 4
    simpa [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3, hb4] using h
  have hmain : ∀ m : ℕ, (P11698191869781157548.a m : ℤ) =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm6 : m < 6
      · interval_cases m <;>
          norm_num [P11698191869781157548.a, Finset.sum_range_succ, hf0, hf1, hf2,
            hf3, hf4, hf5val, hb0, hb1, hb2, hb3, hb4, hb5]
      · have hm6' : 6 ≤ m := by omega
        have hrecb : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] m =
            SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
              [1, -1, 0, 0, 0, -1, 1] (m - 1) +
            SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
              [1, -1, 0, 0, 0, -1, 1] (m - 5) -
            SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1]
              [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
          have h := SequenceMachineLib.ogf_eq_lags [0, 2, 2, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] m (by simpa using hm6') (by simp; omega)
          simp [Finset.sum_range_succ, List.getD] at h
          linarith
        rw [hrecb, ← ih (m - 1) (by omega), ← ih (m - 5) (by omega),
          ← ih (m - 6) (by omega)]
        have h1 := ha_diff m (by omega)
        have h2 := ha_diff (m - 5) (by omega)
        have e : m - 5 - 1 = m - 6 := by omega
        rw [e] at h2
        have hper : (P11698191869781157548.f1 m : ℤ) =
            (P11698191869781157548.f1 (m - 5) : ℤ) := by
          exact_mod_cast hf_period m hm6'
        linarith
  have htarget : A047316 (n + 1) =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    simp [A047316, A047316.P10320612692205538692.a]
  rw [htarget]
  exact hmain n
