import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=2, a(4)=2` -/
theorem A047371.P15645104471594104180.correct : A047371.P15645104471594104180.Spec := by
  intro n
  have hf0 : P15645104471594104180.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 0 (by decide)
    simpa [P15645104471594104180.f1] using h
  have hf1 : P15645104471594104180.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 1 (by decide)
    simpa [P15645104471594104180.f1] using h
  have hf2 : P15645104471594104180.f1 2 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 2 (by decide)
    simpa [P15645104471594104180.f1] using h
  have hf3 : P15645104471594104180.f1 3 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 3 (by decide)
    simpa [P15645104471594104180.f1] using h
  have hf4 : P15645104471594104180.f1 4 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 4 (by decide)
    simpa [P15645104471594104180.f1] using h
  have hb0 : A047371.P266571998249854504.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb1 : A047371.P266571998249854504.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb2 : A047371.P266571998249854504.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb3 : A047371.P266571998249854504.a 3 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb4 : A047371.P266571998249854504.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hf_rec : ∀ k : ℕ, 5 ≤ k → P15645104471594104180.f1 k =
      Nat.factorial (P15645104471594104180.f1 (k - 4)) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([0, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) k (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P15645104471594104180.f1, hlt] using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k → A047371.P266571998249854504.a k =
      A047371.P266571998249854504.a (k - 1) +
      A047371.P266571998249854504.a (k - 4) -
      A047371.P266571998249854504.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047371.P266571998249854504.a, h1, h4, h5] using h
  have hf1or2 : ∀ k : ℕ, 1 ≤ k → P15645104471594104180.f1 k = 1 ∨
      P15645104471594104180.f1 k = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk5 : k < 5
      · interval_cases k <;> simp [hf1, hf2, hf3, hf4]
      · have hk5' : 5 ≤ k := by omega
        rw [hf_rec k hk5']
        rcases ih (k - 4) (by omega) (by omega) with h | h <;> rw [h] <;> decide
  have ha_eq : ∀ m : ℕ, P15645104471594104180.a m =
      ∑ j ∈ Finset.range (m + 1), P15645104471594104180.f1 j := by
    intro m
    simp only [P15645104471594104180.a, SequenceMachineLib.memo_apply]
  have ha_step : ∀ m : ℕ, 1 ≤ m → P15645104471594104180.a m =
      P15645104471594104180.a (m - 1) + P15645104471594104180.f1 m := by
    intro m hm
    rw [ha_eq m, ha_eq (m - 1)]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, Finset.sum_range_succ]
  have hmain : ∀ m : ℕ, (P15645104471594104180.a m : ℤ) =
      A047371.P266571998249854504.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [ha_eq, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hm5 : 5 ≤ m := by omega
        have hs : P15645104471594104180.a m =
            P15645104471594104180.a (m - 1) + P15645104471594104180.f1 m :=
          ha_step m (by omega)
        have step_int : (P15645104471594104180.a m : ℤ) =
            (P15645104471594104180.a (m - 1) : ℤ) +
            (P15645104471594104180.f1 m : ℤ) := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hs
          push_cast at h
          exact h
        have hfname : P15645104471594104180.f1 m =
            P15645104471594104180.f1 (m - 4) := by
          rw [hf_rec m hm5]
          rcases hf1or2 (m - 4) (by omega) with h | h <;> rw [h] <;> decide
        have hfcast : (P15645104471594104180.f1 m : ℤ) =
            (P15645104471594104180.f1 (m - 4) : ℤ) := by
          rw [hfname]
        have hs4 := ha_step (m - 4) (by omega)
        have e : m - 4 - 1 = m - 5 := by omega
        rw [e] at hs4
        have hdiff : (P15645104471594104180.a (m - 4) : ℤ) =
            (P15645104471594104180.a (m - 5) : ℤ) +
            (P15645104471594104180.f1 (m - 4) : ℤ) := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hs4
          push_cast at h
          exact h
        rw [ih (m - 4) (by omega), ih (m - 5) (by omega)] at hdiff
        rw [step_int, ih (m - 1) (by omega), hb_rec m hm5]
        linarith
  have hRHS : A047371 (n + 1) = A047371.P266571998249854504.a n := by
    simp [A047371]
  rw [hmain n, hRHS]
