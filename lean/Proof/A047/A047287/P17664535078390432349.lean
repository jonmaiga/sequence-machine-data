import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*floor((1+n)/5)+n` -/
theorem A047287.P17664535078390432349.correct : A047287.P17664535078390432349.Spec := by
  intro n
  have hfloor : ∀ m : ℕ, ⌊(1 + (m : ℚ)) / 5⌋ = (((1 + m) / 5 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast]
      have h1 : ((1 + m) / 5) * 5 ≤ 1 + m := Nat.div_mul_le_self _ _
      have h1q : ((((1 + m) / 5) * 5 : ℕ) : ℚ) ≤ ((1 + m : ℕ) : ℚ) := by
        exact_mod_cast h1
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1q
      linarith
    · rw [Int.cast_natCast]
      have h2 : 1 + m < ((1 + m) / 5 + 1) * 5 := by omega
      have h2q : ((1 + m : ℕ) : ℚ) < ((((1 + m) / 5 + 1) * 5 : ℕ) : ℚ) := by
        exact_mod_cast h2
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h2q
      linarith
  have key : ∀ k : ℕ, P17664535078390432349.a k = A047287.P1044627375723699757.a k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 6
    · interval_cases k
      · have hr : A047287.P1044627375723699757.a 0 = 0 :=
          SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by decide)
        rw [hr]
        norm_num [P17664535078390432349.a, SequenceMachineLib.memo_apply]
      · have hr : A047287.P1044627375723699757.a 1 = 1 :=
          SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by decide)
        rw [hr]
        norm_num [P17664535078390432349.a, SequenceMachineLib.memo_apply]
      · have hr : A047287.P1044627375723699757.a 2 = 2 :=
          SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by decide)
        rw [hr]
        norm_num [P17664535078390432349.a, SequenceMachineLib.memo_apply]
      · have hr : A047287.P1044627375723699757.a 3 = 3 :=
          SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by decide)
        rw [hr]
        norm_num [P17664535078390432349.a, SequenceMachineLib.memo_apply]
      · have hr : A047287.P1044627375723699757.a 4 = 6 :=
          SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by decide)
        rw [hr]
        norm_num [P17664535078390432349.a, SequenceMachineLib.memo_apply]
      · have hr : A047287.P1044627375723699757.a 5 = 7 :=
          SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by decide)
        rw [hr]
        norm_num [P17664535078390432349.a, SequenceMachineLib.memo_apply]
    · have hstep : A047287.P1044627375723699757.a k =
          A047287.P1044627375723699757.a (k - 1) +
            A047287.P1044627375723699757.a (k - 5) -
            A047287.P1044627375723699757.a (k - 6) := by
        have hle : ([0, 1, 2, 3, 6, 7] : List ℤ).length ≤ k := by
          have hlen : ([0, 1, 2, 3, 6, 7] : List ℤ).length = 6 := rfl
          omega
        simp only [A047287.P1044627375723699757.a]
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        simp [show k - 1 < k by omega, show k - 5 < k by omega, show k - 6 < k by omega]
      rw [hstep, ← ih (k - 1) (by omega), ← ih (k - 5) (by omega), ← ih (k - 6) (by omega)]
      simp only [P17664535078390432349.a, SequenceMachineLib.memo_apply, hfloor]
      omega
  rw [key n]
  simp only [A047287, Nat.add_sub_cancel]
