import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(2-n)/5+n]` -/
theorem A047207.P9087088420433567011.correct : A047207.P9087088420433567011.Spec := by
  intro n
  have hb : ∀ k : ℕ, P5182596554560112218.a k = ((k + (k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [P5182596554560112218.a, SequenceMachineLib.rec_of_lt]
      · have hk5 : 5 ≤ k := by omega
        have hdef : ∀ i : ℕ, P5182596554560112218.a i =
            SequenceMachineLib.rec [0, 1, 3, 4, 5] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) i := fun i => rfl
        have hle : ([0, 1, 3, 4, 5] : List ℤ).length ≤ k := by simp; omega
        rw [hdef k, SequenceMachineLib.rec_of_le _ _ hle]
        dsimp only
        rw [if_pos (show k - 1 < k by omega), if_pos (show k - 4 < k by omega),
          if_pos (show k - 5 < k by omega), ← hdef (k - 1), ← hdef (k - 4), ← hdef (k - 5),
          ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
        have hnat : (k + (k + 2) / 4) + (k - 5 + (k - 5 + 2) / 4) =
            (k - 1 + (k - 1 + 2) / 4) + (k - 4 + (k - 4 + 2) / 4) := by omega
        omega
  have hp : ∀ j : ℕ, ((n : ℚ) < P9087088420433567011.f1 j) ↔ 5 * n < 2 + 4 * j := by
    intro j
    have hf1 : P9087088420433567011.f1 j = (2 - (j : ℚ)) / 5 + (j : ℚ) := by
      simp only [P9087088420433567011.f1, SequenceMachineLib.memo_apply]
      push_cast
      ring
    rw [hf1]
    constructor
    · intro h
      have h2 : (((5 * n : ℕ)) : ℚ) < (((2 + 4 * j : ℕ)) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · intro h
      have h2 : (((5 * n : ℕ)) : ℚ) < (((2 + 4 * j : ℕ)) : ℚ) := by exact_mod_cast h
      push_cast at h2
      linarith
  have hm_p : (n : ℚ) < P9087088420433567011.f1 (n + (n + 2) / 4) := by
    rw [hp]
    omega
  have hm_not : ∀ j : ℕ, j < n + (n + 2) / 4 → ¬ ((n : ℚ) < P9087088420433567011.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k → ¬ ((n : ℚ) < P9087088420433567011.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P9087088420433567011.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P9087088420433567011.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P9087088420433567011.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P9087088420433567011.f1 j) (n + (n + 2) / 4) = 0 :=
    hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P9087088420433567011.f1 j) 0 = n + (n + 2) / 4 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P9087088420433567011.f1 j) hm_p
    rw [hcount] at h
    exact h
  simp only [P9087088420433567011.a, A047207, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq, hnth, hb n]
