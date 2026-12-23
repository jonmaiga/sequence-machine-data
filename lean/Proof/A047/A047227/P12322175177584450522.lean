import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(3, n)/2+n-1)` -/
theorem A047227.P12322175177584450522.correct : A047227.P12322175177584450522.Spec := by
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hsucc2 : ∀ m j : ℕ, Nat.testBit m (j + 2) = Nat.testBit (m / 4) j := by
    intro m j
    have hj : j + 2 = (j + 1) + 1 := by omega
    rw [hj, hsucc m (j + 1), hsucc (m / 2) j]
    norm_num [Nat.div_div_eq_div_mul]
  have hlor : ∀ n : ℕ, Nat.lor 3 n = 4 * (n / 4) + 3 := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 2
    · interval_cases i
      · have h3 : Nat.testBit 3 0 = true := by decide
        have hmod : (4 * (n / 4) + 3) % 2 = 1 := by omega
        have hR : Nat.testBit (4 * (n / 4) + 3) 0 = true := by
          simp [Nat.testBit, Nat.bodd, hmod]
        simp [Nat.testBit_lor, h3, hR]
      · have h3 : Nat.testBit 3 1 = true := by decide
        have hmod : ((4 * (n / 4) + 3) / 2) % 2 = 1 := by omega
        have hR : Nat.testBit (4 * (n / 4) + 3) 1 = true := by
          simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hmod]
        simp [Nat.testBit_lor, h3, hR]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have hpos : 0 < (2 : ℕ) ^ j := by positivity
      have hpow : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by
        rw [pow_add]
        ring
      have hlt : (3 : ℕ) < 2 ^ (j + 2) := by
        rw [hpow]
        omega
      have h3 : Nat.testBit 3 (j + 2) = false := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      have hd : (4 * (n / 4) + 3) / 4 = n / 4 := by omega
      rw [hsucc2 (4 * (n / 4) + 3) j, hd, ← hsucc2 n j]
      simp [Nat.testBit_lor, h3]
  have hclosed : ∀ m : ℕ, P12322175177584450522.a m =
      ((m + 2 * (m / 4) + 1 : ℕ) : ℤ) := by
    intro m
    have hx : ((Nat.lor 3 m : ℚ) / 2 + ((m : ℤ) - 1 : ℚ)) =
        ((m + 2 * (m / 4) : ℕ) : ℚ) + 1 / 2 := by
      rw [hlor m]
      push_cast
      ring
    have hnonneg : (0 : ℚ) ≤ ((Nat.lor 3 m : ℚ) / 2 + ((m : ℤ) - 1 : ℚ)) := by
      rw [hx]
      have hnn : (0 : ℚ) ≤ ((m + 2 * (m / 4) : ℕ) : ℚ) := by positivity
      linarith
    have ha : P12322175177584450522.a m =
        SequenceMachineLib.roundAway ((Nat.lor 3 m : ℚ) / 2 + ((m : ℤ) - 1 : ℚ)) := by
      first | rfl | simp [P12322175177584450522.a]
    rw [ha]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnonneg, hx]
    have harg : (((m + 2 * (m / 4) : ℕ) : ℚ) + 1 / 2 + 1 / 2) =
        ((m + 2 * (m / 4) + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [harg, Int.floor_natCast]
  have hseq : ∀ m : ℕ, A047227.P11666463329436393676.a m =
      ((m + 2 * (m / 4) + 1 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m IH =>
      by_cases hm : m < 5
      · interval_cases m <;> (first | decide | norm_num [A047227.P11666463329436393676.a, SequenceMachineLib.rec_of_lt])
      · push_neg at hm
        have hstep : A047227.P11666463329436393676.a m =
            A047227.P11666463329436393676.a (m - 1) +
              A047227.P11666463329436393676.a (m - 4) -
              A047227.P11666463329436393676.a (m - 5) := by
          have hrec := SequenceMachineLib.rec_of_le ([1, 2, 3, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
            (show ([1, 2, 3, 4, 7] : List ℤ).length ≤ m by simp; exact hm)
          simpa [A047227.P11666463329436393676.a, show m - 1 < m by omega,
            show m - 4 < m by omega, show m - 5 < m by omega] using hrec
        rw [hstep, IH (m - 1) (by omega), IH (m - 4) (by omega), IH (m - 5) (by omega)]
        omega
  intro n
  have hR : A047227 (n + 1) = A047227.P11666463329436393676.a n := by
    first | rfl | simp [A047227]
  rw [hclosed n, hR, hseq n]
