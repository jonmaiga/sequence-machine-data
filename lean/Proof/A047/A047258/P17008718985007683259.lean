import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*n+1-n%3]` -/
theorem A047258.P17008718985007683259.correct : A047258.P17008718985007683259.Spec := by
  classical
  intro n
  have hf : ∀ j, P17008718985007683259.f1 j = (2 * j : ℤ) + (1 - ((j % 3 : ℕ) : ℤ)) := by
    intro j
    simp [P17008718985007683259.f1]
  have hiff : ∀ x : ℕ, (∀ j, P17008718985007683259.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 0 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      have hcases : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hcases with hm | hm | hm | hm | hm | hm
      · exact Or.inl hm
      · exfalso
        apply hx (3 * (x / 6))
        rw [hf]
        omega
      · exfalso
        apply hx (3 * (x / 6) + 1)
        rw [hf]
        omega
      · exfalso
        apply hx (3 * (x / 6) + 2)
        rw [hf]
        omega
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hm)
    · intro hx j hj
      rw [hf j] at hj
      rcases hx with hx | hx | hx <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P17008718985007683259.f1 j ≠ (x : ℤ)) m =
      3 * (m / 6) + (if m % 6 = 0 then 0 else if m % 6 = 5 then 2 else 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P17008718985007683259.f1 j ≠ (m : ℤ)
      · have hm : m % 6 = 0 ∨ m % 6 = 4 ∨ m % 6 = 5 := (hiff m).mp hp
        rw [if_pos hp]
        split_ifs <;> omega
      · have hm : ¬ (m % 6 = 0 ∨ m % 6 = 4 ∨ m % 6 = 5) := fun h => hp ((hiff m).mpr h)
        rw [if_neg hp]
        split_ifs <;> omega
  have hp_g : ∀ j, P17008718985007683259.f1 j ≠ (((2 * n + (2 * n) % 3 : ℕ)) : ℤ) := by
    apply (hiff _).mpr
    have hn6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases hn6 with h | h | h | h | h | h
    · have e : (2 * n) % 3 = 0 := by omega
      rw [e]
      omega
    · have e : (2 * n) % 3 = 2 := by omega
      rw [e]
      omega
    · have e : (2 * n) % 3 = 1 := by omega
      rw [e]
      omega
    · have e : (2 * n) % 3 = 0 := by omega
      rw [e]
      omega
    · have e : (2 * n) % 3 = 2 := by omega
      rw [e]
      omega
    · have e : (2 * n) % 3 = 1 := by omega
      rw [e]
      omega
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P17008718985007683259.f1 j ≠ (x : ℤ))
      (2 * n + (2 * n) % 3) = n := by
    rw [hcount]
    have hn6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases hn6 with h | h | h | h | h | h
    · have e : (2 * n) % 3 = 0 := by omega
      rw [e]
      split_ifs <;> omega
    · have e : (2 * n) % 3 = 2 := by omega
      rw [e]
      split_ifs <;> omega
    · have e : (2 * n) % 3 = 1 := by omega
      rw [e]
      split_ifs <;> omega
    · have e : (2 * n) % 3 = 0 := by omega
      rw [e]
      split_ifs <;> omega
    · have e : (2 * n) % 3 = 2 := by omega
      rw [e]
      split_ifs <;> omega
    · have e : (2 * n) % 3 = 1 := by omega
      rw [e]
      split_ifs <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P17008718985007683259.f1 j ≠ (x : ℤ)) n =
      2 * n + (2 * n) % 3 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P17008718985007683259.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P17008718985007683259.a n = 2 * n + (2 * n) % 3 := by
    simp only [P17008718985007683259.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hB : ∀ k, A047258.P9073791806533743364.a k = (((2 * k + (2 * k) % 3 : ℕ)) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [A047258.P9073791806533743364.a, SequenceMachineLib.rec_of_lt]
    · have hk4 : 4 ≤ k := by omega
      have hstep : A047258.P9073791806533743364.a k =
          A047258.P9073791806533743364.a (k - 1) + A047258.P9073791806533743364.a (k - 3) -
            A047258.P9073791806533743364.a (k - 4) := by
        have h := SequenceMachineLib.rec_of_le ([0, 4, 5, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (show ([0, 4, 5, 6] : List ℤ).length ≤ k by simpa using hk4)
        dsimp only at h
        rw [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
          if_pos (show k - 4 < k by omega)] at h
        exact h
      rw [hstep, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk3 with h | h | h
      · have e0 : (2 * k) % 3 = 0 := by omega
        have e1 : (2 * (k - 1)) % 3 = 1 := by omega
        have e3 : (2 * (k - 3)) % 3 = 0 := by omega
        have e4 : (2 * (k - 4)) % 3 = 1 := by omega
        rw [e0, e1, e3, e4]
        omega
      · have e0 : (2 * k) % 3 = 2 := by omega
        have e1 : (2 * (k - 1)) % 3 = 0 := by omega
        have e3 : (2 * (k - 3)) % 3 = 2 := by omega
        have e4 : (2 * (k - 4)) % 3 = 0 := by omega
        rw [e0, e1, e3, e4]
        omega
      · have e0 : (2 * k) % 3 = 1 := by omega
        have e1 : (2 * (k - 1)) % 3 = 2 := by omega
        have e3 : (2 * (k - 3)) % 3 = 1 := by omega
        have e4 : (2 * (k - 4)) % 3 = 2 := by omega
        rw [e0, e1, e3, e4]
        omega
  rw [ha]
  have hA : A047258 (n + 1) = A047258.P9073791806533743364.a n := rfl
  rw [hA, hB n]
