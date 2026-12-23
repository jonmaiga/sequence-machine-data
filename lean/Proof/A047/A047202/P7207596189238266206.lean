import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*comp[4*n]-n` -/
theorem A047202.P7207596189238266206.correct : A047202.P7207596189238266206.Spec := by
  classical
  intro n
  have hf : ∀ j, P7207596189238266206.f1 j = 4 * j := by
    intro j
    simp [P7207596189238266206.f1]
  have hiff : ∀ x : ℕ, (∀ j, P7207596189238266206.f1 j ≠ x) ↔ x % 4 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x / 4)
      rw [hf]
      omega
    · intro hx j hj
      rw [hf j] at hj
      apply hx
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P7207596189238266206.f1 j ≠ x) m = m - (m + 3) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 4 = 0
      · have hp : ¬ (∀ j, P7207596189238266206.f1 j ≠ m) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P7207596189238266206.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P7207596189238266206.f1 j ≠ (4 * (n / 3) + (n % 3) + 1) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P7207596189238266206.f1 j ≠ x) (4 * (n / 3) + (n % 3) + 1) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P7207596189238266206.f1 j ≠ x) n = 4 * (n / 3) + (n % 3) + 1 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P7207596189238266206.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P7207596189238266206.a n = ((5 * (n / 3) + (n % 3) + 2 : ℕ) : ℤ) := by
    simp only [P7207596189238266206.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
    omega
  have hR : ∀ k, A047202.P12705462691346672858.a k = ((5 * (k / 3) + (k % 3) + 2 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · have hseed := SequenceMachineLib.rec_of_lt ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show k < ([2, 3, 4, 7] : List ℤ).length by simpa using hk)
      simp only [A047202.P12705462691346672858.a]
      rw [hseed]
      interval_cases k <;> norm_num
    · have hk4 : 4 ≤ k := by omega
      have hstep : A047202.P12705462691346672858.a k =
          A047202.P12705462691346672858.a (k - 1) + A047202.P12705462691346672858.a (k - 3) -
            A047202.P12705462691346672858.a (k - 4) := by
        have hle : ([2, 3, 4, 7] : List ℤ).length ≤ k := by simpa using hk4
        have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
        simp only [A047202.P12705462691346672858.a]
        rw [h]
        simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
      rw [hstep, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      omega
  have hRHS : A047202 (n + 1) = ((5 * (n / 3) + (n % 3) + 2 : ℕ) : ℤ) := by
    simpa [A047202] using hR n
  rw [ha, hRHS]
