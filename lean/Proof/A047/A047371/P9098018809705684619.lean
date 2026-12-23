import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n/3+n+1]+n` -/
theorem A047371.P9098018809705684619.correct : A047371.P9098018809705684619.Spec := by
  intro n
  have hmain : ∀ k : ℕ, (((3 * k + 1) / 4 + k : ℕ) : ℤ) =
      A047371.P266571998249854504.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;>
          norm_num [A047371.P266571998249854504.a, SequenceMachineLib.rec_of_lt]
      · have hk5 : 5 ≤ k := by omega
        have hr : A047371.P266571998249854504.a k =
            A047371.P266571998249854504.a (k - 1) +
              A047371.P266571998249854504.a (k - 4) -
                A047371.P266571998249854504.a (k - 5) := by
          have hlen : ([0, 2, 3, 5, 7] : List ℤ).length ≤ k := by
            have hlen5 : ([0, 2, 3, 5, 7] : List ℤ).length = 5 := rfl
            rw [hlen5]
            omega
          simp only [A047371.P266571998249854504.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show k - 1 < k by omega, show k - 4 < k by omega,
            show k - 5 < k by omega]
        rw [hr, ← ih (k - 1) (by omega), ← ih (k - 4) (by omega),
          ← ih (k - 5) (by omega)]
        have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm
        · have e1 : (3 * k + 1) / 4 = 3 * (k / 4) := by omega
          have e2 : (3 * (k - 1) + 1) / 4 = 3 * (k / 4) - 1 := by omega
          have e3 : (3 * (k - 4) + 1) / 4 = 3 * (k / 4) - 3 := by omega
          have e4 : (3 * (k - 5) + 1) / 4 = 3 * (k / 4) - 4 := by omega
          rw [e1, e2, e3, e4]
          omega
        · have e1 : (3 * k + 1) / 4 = 3 * (k / 4) + 1 := by omega
          have e2 : (3 * (k - 1) + 1) / 4 = 3 * (k / 4) := by omega
          have e3 : (3 * (k - 4) + 1) / 4 = 3 * (k / 4) - 2 := by omega
          have e4 : (3 * (k - 5) + 1) / 4 = 3 * (k / 4) - 3 := by omega
          rw [e1, e2, e3, e4]
          omega
        · have e1 : (3 * k + 1) / 4 = 3 * (k / 4) + 1 := by omega
          have e2 : (3 * (k - 1) + 1) / 4 = 3 * (k / 4) + 1 := by omega
          have e3 : (3 * (k - 4) + 1) / 4 = 3 * (k / 4) - 2 := by omega
          have e4 : (3 * (k - 5) + 1) / 4 = 3 * (k / 4) - 2 := by omega
          rw [e1, e2, e3, e4]
          omega
        · have e1 : (3 * k + 1) / 4 = 3 * (k / 4) + 2 := by omega
          have e2 : (3 * (k - 1) + 1) / 4 = 3 * (k / 4) + 1 := by omega
          have e3 : (3 * (k - 4) + 1) / 4 = 3 * (k / 4) - 1 := by omega
          have e4 : (3 * (k - 5) + 1) / 4 = 3 * (k / 4) - 2 := by omega
          rw [e1, e2, e3, e4]
          omega
  have hp : ∀ j : ℕ, ((n : ℚ) < P9098018809705684619.f1 j) ↔
      3 * n < 4 * j + 3 := by
    intro j
    simp only [P9098018809705684619.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h2 : (((3 * n : ℕ)) : ℚ) < (((4 * j + 3 : ℕ)) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · intro h
      have h1 : (((3 * n : ℕ)) : ℚ) < (((4 * j + 3 : ℕ)) : ℚ) := by
        exact_mod_cast h
      push_cast at h1
      linarith
  have hm_p : (n : ℚ) < P9098018809705684619.f1 ((3 * n + 1) / 4) := by
    rw [hp]
    omega
  have hm_not : ∀ j : ℕ, j < (3 * n + 1) / 4 →
      ¬ ((n : ℚ) < P9098018809705684619.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    omega
  have hcount_gen : ∀ m : ℕ, (∀ j : ℕ, j < m →
      ¬ ((n : ℚ) < P9098018809705684619.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P9098018809705684619.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        rfl
    | succ m ih =>
        intro hm
        have hm0 : ∀ j : ℕ, j < m → ¬ ((n : ℚ) < P9098018809705684619.f1 j) :=
          fun j hj => hm j (by omega)
        have hmm : ¬ ((n : ℚ) < P9098018809705684619.f1 m) := hm m (by omega)
        rw [Nat.count_succ, ih hm0]
        simp [hmm]
  have hcount : Nat.count (fun j => (n : ℚ) < P9098018809705684619.f1 j)
      ((3 * n + 1) / 4) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P9098018809705684619.f1 j) 0 =
      (3 * n + 1) / 4 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P9098018809705684619.f1 j) hm_p
    rw [hcount] at h
    exact h
  have hR : A047371 (n + 1) = A047371.P266571998249854504.a n := by
    simp [A047371]
  simp only [P9098018809705684619.a, SequenceMachineLib.memo_apply]
  rw [SequenceMachineLib.nth_eq, hnth, hR, ← hmain n]
