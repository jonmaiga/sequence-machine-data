import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+6]` with `a(0)=0` -/
theorem A047253.P602665219370372563.correct : A047253.P602665219370372563.Spec := by
  classical
  intro n
  have hf1 : ∀ k, P602665219370372563.f1 k = 6 * k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k = 0
      · subst hk
        have h := SequenceMachineLib.rec_of_lt [0] (fun n f => f (n - 1) + 6) (n := 0) (by simp)
        simpa [P602665219370372563.f1] using h
      · have hk1 : 1 ≤ k := by omega
        have h := SequenceMachineLib.rec_of_le [0] (fun n f => f (n - 1) + 6) (n := k) (by simpa using hk1)
        have hstep : P602665219370372563.f1 k = P602665219370372563.f1 (k - 1) + 6 := by
          simpa [P602665219370372563.f1, show k - 1 < k by omega] using h
        rw [hstep, ih (k - 1) (by omega)]
        omega
  have hp_iff : ∀ m, (∀ j, P602665219370372563.f1 j ≠ m) ↔ m % 6 ≠ 0 := by
    intro m
    constructor
    · intro h hm
      exact h (m / 6) (by rw [hf1 (m / 6)]; omega)
    · intro hm j hj
      rw [hf1 j] at hj
      apply hm
      omega
  have hcount_form : ∀ m, Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) m = m - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 0
      · have hnp : ¬ (∀ j, P602665219370372563.f1 j ≠ m) := by
          intro hp
          have hne := (hp_iff m).mp hp
          omega
        rw [if_neg hnp]
        omega
      · have hp : ∀ j, P602665219370372563.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hp]
        omega
  have hInf : Set.Infinite {x : ℕ | ∀ j, P602665219370372563.f1 j ≠ x} := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 6 * k + 1)
    · intro x y hxy
      dsimp only at hxy
      omega
    · intro k
      show ∀ j, P602665219370372563.f1 j ≠ 6 * k + 1
      intro j hj
      rw [hf1 j] at hj
      omega
  have hpb : ∀ j, P602665219370372563.f1 j ≠ n + (n + 5) / 5 := by
    intro j hj
    rw [hf1 j] at hj
    omega
  have hcountb : Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) (n + (n + 5) / 5) = n := by
    rw [hcount_form (n + (n + 5) / 5)]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n = n + (n + 5) / 5 := by
    have hc_mem : ∀ j, P602665219370372563.f1 j ≠ Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n :=
      Nat.nth_mem_of_infinite hInf n
    have hc_count : Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n) = n :=
      Nat.count_nth_of_infinite hInf n
    have hmono : ∀ x y : ℕ, x ≤ y → Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) x ≤ Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) y := by
      intro x y hxy
      rw [hcount_form x, hcount_form y]
      omega
    have hpc : (fun x => ∀ j, P602665219370372563.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n) := hc_mem
    have hsucc_c : Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n + 1) = n + 1 := by
      rw [Nat.count_succ, if_pos hpc, hc_count]
    have hpb' : (fun x => ∀ j, P602665219370372563.f1 j ≠ x) (n + (n + 5) / 5) := hpb
    have hsucc_b : Nat.count (fun x => ∀ j, P602665219370372563.f1 j ≠ x) (n + (n + 5) / 5 + 1) = n + 1 := by
      rw [Nat.count_succ, if_pos hpb', hcountb]
    have h1 : ¬ Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n < n + (n + 5) / 5 := by
      intro hlt
      have hle := hmono _ _ (show Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n + 1 ≤ n + (n + 5) / 5 by omega)
      omega
    have h2 : ¬ n + (n + 5) / 5 < Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n := by
      intro hlt
      have hle := hmono _ _ (show n + (n + 5) / 5 + 1 ≤ Nat.nth (fun x => ∀ j, P602665219370372563.f1 j ≠ x) n by omega)
      omega
    omega
  have ha : P602665219370372563.a n = n + (n + 5) / 5 := by
    simpa [P602665219370372563.a, SequenceMachineLib.nth_eq] using hnth
  have hfloor : ⌊((n : ℚ) + 5) / 5⌋ = (((n + 5) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (((n + 5) / 5 : ℕ) : ℚ) * 5 ≤ (n : ℚ) + 5 := by
      have h1n : ((n + 5) / 5) * 5 ≤ n + 5 := by omega
      exact_mod_cast h1n
    have h2 : (n : ℚ) + 5 < ((((n + 5) / 5 : ℕ) : ℚ) + 1) * 5 := by
      have h2n : n + 5 < (((n + 5) / 5) + 1) * 5 := by omega
      exact_mod_cast h2n
    constructor
    · simp only [Int.cast_natCast]
      linarith
    · simp only [Int.cast_natCast]
      linarith
  rw [ha]
  show ((n + (n + 5) / 5 : ℕ) : ℤ) = (n : ℤ) + ⌊((n : ℚ) + 5) / 5⌋
  rw [hfloor, Nat.cast_add]
