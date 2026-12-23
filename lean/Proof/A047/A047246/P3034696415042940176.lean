import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(n, -4)/2+n` -/
theorem A047246.P3034696415042940176.correct : A047246.P3034696415042940176.Spec := by
  intro n
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-4) = ((m - m % 4 : ℕ) : ℤ) := by
    intro m
    have e : Int.land (m : ℤ) (-4) = ((m.ldiff 3 : ℕ) : ℤ) := rfl
    have hm : m.ldiff 3 = m - m % 4 := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_ldiff]
        have h3 : Nat.testBit 3 0 = true := by decide
        rw [h3]
        simp only [Bool.not_true, Bool.and_false]
        have hev : (m - m % 4) % 2 = 0 := by omega
        simp [hev]
      | succ i =>
        cases i with
        | zero =>
          rw [Nat.testBit_ldiff]
          have h3 : Nat.testBit 3 1 = true := by decide
          rw [h3]
          simp only [Bool.not_true, Bool.and_false]
          have hev : ((m - m % 4) / 2) % 2 = 0 := by omega
          rw [Nat.testBit_succ]
          simp [hev]
        | succ j =>
          rw [Nat.testBit_ldiff]
          have h3 : Nat.testBit 3 (j + 1 + 1) = false := by
            rw [Nat.testBit_succ, Nat.testBit_succ]
            show Nat.testBit 0 j = false
            simp
          rw [h3]
          simp only [Bool.not_false, Bool.and_true]
          have hdiv : (m - m % 4) / 2 / 2 = m / 2 / 2 := by omega
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    rw [e, hm]
  have hR : ∀ m : ℕ, (A047246 (m + 1) : ℚ) =
      ((A047246.P8842605921146798613.a m : ℕ) : ℚ) := by
    intro m
    simp [A047246]
  have hseed : ∀ m : ℕ, m < 4 → A047246.P8842605921146798613.a m = m := by
    intro m hm
    interval_cases m
    · exact SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
        (fun n a => a (n - 4) + 6)
        (show (0 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    · exact SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
        (fun n a => a (n - 4) + 6)
        (show (1 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    · exact SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
        (fun n a => a (n - 4) + 6)
        (show (2 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    · exact SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
        (fun n a => a (n - 4) + 6)
        (show (3 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · show ((Int.land (n : ℤ) (-4) : ℚ) / 2 + (n : ℚ)) = (A047246 (n + 1) : ℚ)
      rw [hland n, hR n, hseed n hn]
      have hmod : n % 4 = n := by omega
      rw [hmod]
      simp
    · have hn4 : 4 ≤ n := by omega
      have hb : A047246.P8842605921146798613.a n =
          A047246.P8842605921146798613.a (n - 4) + 6 := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3] : List ℕ)
          (fun n a => a (n - 4) + 6)
          (show ([0, 1, 2, 3] : List ℕ).length ≤ n by simpa using hn4)
        dsimp only at h
        rw [if_pos (show n - 4 < n by omega)] at h
        exact h
      have hbQ : ((A047246.P8842605921146798613.a n : ℕ) : ℚ) =
          ((A047246.P8842605921146798613.a (n - 4) : ℕ) : ℚ) + 6 := by
        exact_mod_cast hb
      have ih' := ih (n - 4) (by omega)
      rw [hR] at ih'
      have ih'' : ((Int.land ((n - 4 : ℕ) : ℤ) (-4) : ℚ) / 2 + ((n - 4 : ℕ) : ℚ)) =
          ((A047246.P8842605921146798613.a (n - 4) : ℕ) : ℚ) := ih'
      rw [hland] at ih''
      simp only [Int.cast_natCast] at ih''
      show ((Int.land (n : ℤ) (-4) : ℚ) / 2 + (n : ℚ)) = (A047246 (n + 1) : ℚ)
      rw [hland n, hR n, hbQ]
      simp only [Int.cast_natCast]
      have hcast : ((n - n % 4 : ℕ) : ℚ) =
          (((n - 4) - (n - 4) % 4 : ℕ) : ℚ) + 4 := by
        have hnat : n - n % 4 = ((n - 4) - (n - 4) % 4) + 4 := by omega
        exact_mod_cast hnat
      have hcastn : (n : ℚ) = ((n - 4 : ℕ) : ℚ) + 4 := by
        have hnat : n = (n - 4) + 4 := by omega
        exact_mod_cast hnat
      rw [hcast]
      linarith [ih'', hcastn]
