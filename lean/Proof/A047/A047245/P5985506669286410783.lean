import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=7` -/
theorem A047245.P5985506669286410783.correct : A047245.P5985506669286410783.Spec := by
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have h1 : m / 3 * 3 ≤ m := Nat.div_mul_le_self m 3
    have h2 : m < (m / 3 + 1) * 3 := by omega
    have h1q : ((m / 3 : ℕ) : ℚ) * 3 ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < (((m / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_natCast]
      linarith [h1q]
    · simp only [Int.cast_natCast]
      linarith [h2q]
  have key : ∀ n : ℕ, P5985506669286410783.a n = 3 * ⌊(n : ℚ) / 3⌋ + (n + 1 : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have h0 : P5985506669286410783.a 0 = 1 :=
            SequenceMachineLib.rec_of_lt ([1, 2, 3, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
          rw [h0, hfloor 0]
          norm_num
        · have h1 : P5985506669286410783.a 1 = 2 :=
            SequenceMachineLib.rec_of_lt ([1, 2, 3, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
          rw [h1, hfloor 1]
          norm_num
        · have h2 : P5985506669286410783.a 2 = 3 :=
            SequenceMachineLib.rec_of_lt ([1, 2, 3, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
          rw [h2, hfloor 2]
          norm_num
        · have h3 : P5985506669286410783.a 3 = 7 :=
            SequenceMachineLib.rec_of_lt ([1, 2, 3, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
          rw [h3, hfloor 3]
          norm_num
      · have hlt1 : n - 1 < n := by omega
        have hlt3 : n - 3 < n := by omega
        have hlt4 : n - 4 < n := by omega
        have hlen : ([1, 2, 3, 7] : List ℤ).length ≤ n := by
          simp
          omega
        have hrec : P5985506669286410783.a n =
            P5985506669286410783.a (n - 1) + P5985506669286410783.a (n - 3) -
              P5985506669286410783.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simp [hlt1, hlt3, hlt4] at h
          exact h
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega),
          hfloor n, hfloor (n - 1), hfloor (n - 3), hfloor (n - 4)]
        omega
  intro n
  rw [key n]
  have hR : A047245 (n + 1) = 3 * ⌊(n : ℚ) / 3⌋ + (n + 1 : ℤ) := rfl
  rw [hR]
