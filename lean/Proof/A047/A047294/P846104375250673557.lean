import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2, a(4)=2` -/
theorem A047294.P846104375250673557.correct : A047294.P846104375250673557.Spec := by
  intro n
  have hf0 : P846104375250673557.f1 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 1, 2, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 0 (by decide)
    simpa [P846104375250673557.f1] using h
  have hf1 : P846104375250673557.f1 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 1, 2, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 1 (by decide)
    simpa [P846104375250673557.f1] using h
  have hf2 : P846104375250673557.f1 2 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 1, 2, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 2 (by decide)
    simpa [P846104375250673557.f1] using h
  have hf3 : P846104375250673557.f1 3 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 1, 2, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 3 (by decide)
    simpa [P846104375250673557.f1] using h
  have hf4 : P846104375250673557.f1 4 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 1, 2, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) 4 (by decide)
    simpa [P846104375250673557.f1] using h
  have hb0 : A047294.P7003508793639367296.a 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 4, 6, 8] : List ℤ)
      (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 0 (by decide)
    simpa [A047294.P7003508793639367296.a] using h
  have hb1 : A047294.P7003508793639367296.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 4, 6, 8] : List ℤ)
      (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 1 (by decide)
    simpa [A047294.P7003508793639367296.a] using h
  have hb2 : A047294.P7003508793639367296.a 2 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 4, 6, 8] : List ℤ)
      (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 2 (by decide)
    simpa [A047294.P7003508793639367296.a] using h
  have hb3 : A047294.P7003508793639367296.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 4, 6, 8] : List ℤ)
      (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 3 (by decide)
    simpa [A047294.P7003508793639367296.a] using h
  have hb4 : A047294.P7003508793639367296.a 4 = 8 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 4, 6, 8] : List ℤ)
      (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 4 (by decide)
    simpa [A047294.P7003508793639367296.a] using h
  have hf_rec : ∀ k : ℕ, 5 ≤ k → P846104375250673557.f1 k =
      Nat.factorial (P846104375250673557.f1 (k - 4)) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([1, 1, 2, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) k (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P846104375250673557.f1, hlt] using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k →
      A047294.P7003508793639367296.a k =
        A047294.P7003508793639367296.a (k - 1) +
          A047294.P7003508793639367296.a (k - 4) -
            A047294.P7003508793639367296.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([1, 2, 4, 6, 8] : List ℤ)
      (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) k (by simpa using hk)
    have hlt1 : k - 1 < k := by omega
    have hlt4 : k - 4 < k := by omega
    have hlt5 : k - 5 < k := by omega
    simpa [A047294.P7003508793639367296.a, hlt1, hlt4, hlt5] using h
  have hf_mem : ∀ k : ℕ, P846104375250673557.f1 k = 1 ∨
      P846104375250673557.f1 k = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        rw [hf_rec k hk5]
        rcases ih (k - 4) (by omega) with h | h
        · left
          rw [h]
          decide
        · right
          rw [h]
          decide
  have hf_period : ∀ k : ℕ, 5 ≤ k → P846104375250673557.f1 k =
      P846104375250673557.f1 (k - 4) := by
    intro k hk
    rw [hf_rec k hk]
    rcases hf_mem (k - 4) with h | h <;> rw [h] <;> decide
  have ha_unfold : ∀ k : ℕ, P846104375250673557.a k =
      ∑ j ∈ Finset.range (k + 1), P846104375250673557.f1 j := by
    intro k
    simp only [P846104375250673557.a, SequenceMachineLib.memo_apply]
  have hstep : ∀ m : ℕ, 1 ≤ m → (P846104375250673557.a m : ℤ) =
      (P846104375250673557.a (m - 1) : ℤ) + (P846104375250673557.f1 m : ℤ) := by
    intro m hm
    have hnat : P846104375250673557.a m =
        P846104375250673557.a (m - 1) + P846104375250673557.f1 m := by
      rw [ha_unfold m, ha_unfold (m - 1), show m - 1 + 1 = m by omega,
        Finset.sum_range_succ]
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat
    push_cast at hcast
    exact hcast
  have hmain : ∀ k : ℕ, (P846104375250673557.a k : ℤ) =
      A047294.P7003508793639367296.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;>
          norm_num [ha_unfold, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4,
            hb0, hb1, hb2, hb3, hb4]
      · have hk5 : 5 ≤ k := by omega
        have ih1 := ih (k - 1) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have ih5 := ih (k - 5) (by omega)
        rw [hb_rec k hk5, ← ih1, ← ih4, ← ih5]
        have e1 := hstep k (by omega)
        have e4 := hstep (k - 4) (by omega)
        have he4 : k - 4 - 1 = k - 5 := by omega
        rw [he4] at e4
        have ep : (P846104375250673557.f1 k : ℤ) =
            (P846104375250673557.f1 (k - 4) : ℤ) := by
          exact_mod_cast hf_period k hk5
        rw [e1, ep, e4]
        ring
  simpa [A047294] using hmain n
