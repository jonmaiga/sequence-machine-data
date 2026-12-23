import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n+1-fp[2*n/3+n]` -/
theorem A047332.P12151550246293271742.correct : A047332.P12151550246293271742.Spec := by
  intro n
  set m := 3 * n / 5 + 1 with hm
  have hlt_nat : 3 * n < 5 * m := by omega
  have hps : (n : ℚ) < P12151550246293271742.f1 m := by
    simp only [P12151550246293271742.f1, SequenceMachineLib.memo_apply]
    have hc : ((3 * n : ℕ) : ℚ) < ((5 * m : ℕ) : ℚ) := by exact_mod_cast hlt_nat
    push_cast at hc
    linarith
  have hp_not : ∀ j : ℕ, j < m → ¬ (n : ℚ) < P12151550246293271742.f1 j := by
    intro j hj h
    simp only [P12151550246293271742.f1, SequenceMachineLib.memo_apply] at h
    have hc : ((3 * n : ℕ) : ℚ) < ((5 * j : ℕ) : ℚ) := by
      push_cast
      linarith
    have hNat : 3 * n < 5 * j := by exact_mod_cast hc
    omega
  have hcount_aux : ∀ k : ℕ, k ≤ m →
      Nat.count (fun j => (n : ℚ) < P12151550246293271742.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, ih (by omega)]
      have hknot : ¬ (n : ℚ) < P12151550246293271742.f1 k := hp_not k (by omega)
      simp [hknot]
  have hcount : Nat.count (fun j => (n : ℚ) < P12151550246293271742.f1 j) m = 0 :=
    hcount_aux _ le_rfl
  have hnth : Nat.nth (fun j => (n : ℚ) < P12151550246293271742.f1 j) 0 = m := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P12151550246293271742.f1 j) hps
    rw [hcount] at h
    exact h
  have key : ∀ k : ℕ, (A047332.P15799004001134296057.a k : ℤ) =
      2 * (k : ℤ) - ((3 * k / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt] <;> norm_num
      · have hk5 : 5 ≤ k := by omega
        have hrec : A047332.P15799004001134296057.a k =
            A047332.P15799004001134296057.a (k - 5) + 7 := by
          unfold A047332.P15799004001134296057.a
          rw [SequenceMachineLib.rec_of_le _ _ hk5]
          have hlt5 : k - 5 < k := by omega
          simp [hlt5]
        have hrecZ : (A047332.P15799004001134296057.a k : ℤ) =
            (A047332.P15799004001134296057.a (k - 5) : ℤ) + 7 := by
          simp only [hrec, Nat.cast_add, Nat.cast_ofNat]
        have ih5 := ih (k - 5) (by omega)
        have hdiv : 3 * k / 5 = 3 * (k - 5) / 5 + 3 := by omega
        have hsub : ((k - 5 : ℕ) : ℤ) = (k : ℤ) - 5 := by omega
        rw [hrecZ, ih5, hdiv, hsub]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        ring
  have hkey_n := key n
  unfold P12151550246293271742.a
  unfold A047332
  simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth, Nat.add_sub_cancel]
  rw [hkey_n, hm]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  ring
