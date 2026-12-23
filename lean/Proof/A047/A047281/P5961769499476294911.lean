import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-gcd(3, n)]-1` -/
theorem A047281.P5961769499476294911.correct : A047281.P5961769499476294911.Spec := by
  intro n
  have hf : ∀ j : ℕ, P5961769499476294911.f1 j = if 3 ∣ j then (1 : ℤ) else 3 := by
    intro j
    by_cases hj : 3 ∣ j
    · have hg : Nat.gcd 3 j = 3 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_left 3 j) (Nat.dvd_gcd dvd_rfl hj)
      simp only [P5961769499476294911.f1, SequenceMachineLib.memo_apply]
      rw [hg, if_pos hj]
      norm_num
    · have hg : Nat.gcd 3 j = 1 := by
        have hprime : Nat.Prime 3 := by norm_num
        rcases (Nat.dvd_prime hprime).mp (Nat.gcd_dvd_left 3 j) with h | h
        · exact h
        · exfalso
          apply hj
          rw [← h]
          exact Nat.gcd_dvd_right 3 j
      simp only [P5961769499476294911.f1, SequenceMachineLib.memo_apply]
      rw [hg, if_neg hj]
      norm_num
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have hdecomp : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      have h := Nat.div_add_mod m 3
      exact_mod_cast h.symm
    have hlt : ((m % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt m (by norm_num)
    have hnn : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) := by positivity
    have hcast : (((m / 3 : ℕ) : ℤ) : ℚ) = ((m / 3 : ℕ) : ℚ) := by norm_cast
    rw [hcast]
    constructor <;> linarith
  have hA : ∀ m : ℕ, A047281 (m + 1) = 3 * (m : ℤ) - 2 * ⌊(m : ℚ) / 3⌋ := by
    intro m
    simp [A047281, A047281.P516580499956932432.a]
  have hsum : ∀ k : ℕ, P5961769499476294911.a (k + 1) =
      P5961769499476294911.a k + P5961769499476294911.f1 (k + 1) := by
    intro k
    simp only [P5961769499476294911.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  induction n with
  | zero =>
    simp [P5961769499476294911.a, P5961769499476294911.f1, hA]
  | succ n ih =>
    rw [hsum n, ih, hA n, hA (n + 1), hf (n + 1), hfloor n, hfloor (n + 1)]
    by_cases hdvd : 3 ∣ n + 1
    · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
      rw [if_pos hdvd, hdiv]
      push_cast
      ring
    · have hdiv : (n + 1) / 3 = n / 3 := by omega
      rw [if_neg hdvd, hdiv]
      push_cast
      ring
