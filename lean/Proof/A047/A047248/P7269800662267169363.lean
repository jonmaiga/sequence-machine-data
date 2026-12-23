import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)!]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=1` -/
theorem A047248.P7269800662267169363.correct : A047248.P7269800662267169363.Spec := by
  intro n
  have hf_0 : P7269800662267169363.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 1]
      (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 0) (by simp)
    simpa [P7269800662267169363.f1] using h
  have hf_1 : P7269800662267169363.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 1]
      (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 1) (by simp)
    simpa [P7269800662267169363.f1] using h
  have hf_2 : P7269800662267169363.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 1]
      (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 2) (by simp)
    simpa [P7269800662267169363.f1] using h
  have hf_3 : P7269800662267169363.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 1]
      (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 3) (by simp)
    simpa [P7269800662267169363.f1] using h
  have hf_4 : P7269800662267169363.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 1]
      (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 4) (by simp)
    simpa [P7269800662267169363.f1] using h
  have hf_rec5 : ∀ k : ℕ, P7269800662267169363.f1 (k + 5) =
      Nat.factorial (P7269800662267169363.f1 k) := by
    intro k
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 2, 1, 1, 1]
      (fun n f1 => Nat.factorial (f1 (n - 5))) (n := k + 5) (Nat.le_add_left 5 k)
    simp only [P7269800662267169363.f1]
    rw [h]
    have hk : k < k + 5 := by omega
    simp [hk]
  have hf_5 : P7269800662267169363.f1 5 = 1 := by
    simpa [hf_0] using hf_rec5 0
  have hf_pos : ∀ m : ℕ, 1 ≤ m →
      P7269800662267169363.f1 m = 1 ∨ P7269800662267169363.f1 m = 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hlt : m < 5
      · interval_cases m <;> simp [hf_1, hf_2, hf_3, hf_4]
      · have hm5 : 5 ≤ m := by omega
        have hfm : P7269800662267169363.f1 m =
            Nat.factorial (P7269800662267169363.f1 (m - 5)) := by
          have hh := hf_rec5 (m - 5)
          rwa [Nat.sub_add_cancel hm5] at hh
        by_cases hz : m - 5 = 0
        · left
          simp [hfm, hz, hf_0]
        · have hpos : 1 ≤ m - 5 := by omega
          have hor := ih (m - 5) (by omega) hpos
          cases hor with
          | inl h1 =>
            left
            simp [hfm, h1]
          | inr h2 =>
            right
            simp [hfm, h2]
  have hf_period : ∀ k : ℕ, 1 ≤ k →
      P7269800662267169363.f1 (k + 5) = P7269800662267169363.f1 k := by
    intro k hk
    have hor := hf_pos k hk
    cases hor with
    | inl h => simp [hf_rec5 k, h]
    | inr h => simp [hf_rec5 k, h]
  have ha_step : ∀ k : ℕ, P7269800662267169363.a (k + 1) =
      P7269800662267169363.a k + P7269800662267169363.f1 (k + 1) := by
    intro k
    simp [P7269800662267169363.a, Finset.sum_range_succ]
  have ha_rec : ∀ n : ℕ, 6 ≤ n →
      (P7269800662267169363.a n : ℤ) =
        (P7269800662267169363.a (n - 1) : ℤ) +
        (P7269800662267169363.a (n - 5) : ℤ) -
        (P7269800662267169363.a (n - 6) : ℤ) := by
    intro n hn
    have hstepn : P7269800662267169363.a n =
        P7269800662267169363.a (n - 1) + P7269800662267169363.f1 n := by
      have hh := ha_step (n - 1)
      rwa [show n - 1 + 1 = n by omega] at hh
    have hstep5 : P7269800662267169363.a (n - 5) =
        P7269800662267169363.a (n - 6) + P7269800662267169363.f1 (n - 5) := by
      have hh := ha_step (n - 6)
      rwa [show n - 6 + 1 = n - 5 by omega] at hh
    have hper : P7269800662267169363.f1 n = P7269800662267169363.f1 (n - 5) := by
      have hh := hf_period (n - 5) (by omega)
      rwa [show n - 5 + 5 = n by omega] at hh
    have e1 : (P7269800662267169363.a n : ℤ) =
        (P7269800662267169363.a (n - 1) : ℤ) +
        (P7269800662267169363.f1 n : ℤ) := by
      exact_mod_cast hstepn
    have e2 : (P7269800662267169363.a (n - 5) : ℤ) =
        (P7269800662267169363.a (n - 6) : ℤ) +
        (P7269800662267169363.f1 (n - 5) : ℤ) := by
      exact_mod_cast hstep5
    have eper : (P7269800662267169363.f1 n : ℤ) =
        (P7269800662267169363.f1 (n - 5) : ℤ) := by
      exact_mod_cast hper
    linarith [e1, e2, eper]
  have hb_0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hb_1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_0]
  have hb_2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_0, hb_1]
  have hb_3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_0, hb_1, hb_2]
  have hb_4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_0, hb_1, hb_2, hb_3]
  have hb_5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb_0, hb_1, hb_2, hb_3, hb_4]
  have ha_0 : P7269800662267169363.a 0 = 0 := by
    simp [P7269800662267169363.a, hf_0]
  have ha_1 : P7269800662267169363.a 1 = 2 := by
    simp [P7269800662267169363.a, Finset.sum_range_succ, hf_0, hf_1]
  have ha_2 : P7269800662267169363.a 2 = 3 := by
    simp [P7269800662267169363.a, Finset.sum_range_succ, hf_0, hf_1, hf_2]
  have ha_3 : P7269800662267169363.a 3 = 4 := by
    simp [P7269800662267169363.a, Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3]
  have ha_4 : P7269800662267169363.a 4 = 5 := by
    simp [P7269800662267169363.a, Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3, hf_4]
  have ha_5 : P7269800662267169363.a 5 = 6 := by
    simp [P7269800662267169363.a, Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3, hf_4, hf_5]
  have hogf_rec : ∀ n : ℕ, 6 ≤ n →
      SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
        SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
        SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n
      (by show 6 ≤ n; omega) (by show 7 ≤ n + 1; omega)
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hmain : ∀ n : ℕ, (P7269800662267169363.a n : ℤ) =
      SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;>
          simp [ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, hb_0, hb_1, hb_2, hb_3, hb_4, hb_5]
      · have hn6 : 6 ≤ n := by omega
        rw [ha_rec n hn6, hogf_rec n hn6, ih (n - 1) (by omega),
          ih (n - 5) (by omega), ih (n - 6) (by omega)]
  rw [hmain n]
  simp only [A047248, A047248.P18055925771588462977.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
