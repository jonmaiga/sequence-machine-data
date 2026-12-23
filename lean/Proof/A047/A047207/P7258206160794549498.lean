import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(1, n)/4)+n` -/
theorem A047207.P7258206160794549498.correct : A047207.P7258206160794549498.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have hlor : ∀ n : ℕ, Nat.lor 1 n = 2 * (n / 2) + 1 := by
    intro n
    obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · subst hk
      have hd : (2 * k) / 2 = k := by omega
      rw [hd]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
          have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
      | succ j =>
          have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
            rw [pow_succ]
            have hpos : 0 < (2 : ℕ) ^ j := by positivity
            omega
          have h1 : Nat.testBit 1 (j + 1) = false := by first | exact Nat.testBit_one_succ j | simp [Nat.testBit_one] | simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hd1 : (2 * k) / 2 = k := by omega
          have hd2 : (2 * k + 1) / 2 = k := by omega
          simp [Nat.testBit_lor, h1, hsucc, hd1, hd2, hdiv_lor]
    · subst hk
      have hd : (2 * k + 1) / 2 = k := by omega
      rw [hd]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
          have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
      | succ j =>
          have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
            rw [pow_succ]
            have hpos : 0 < (2 : ℕ) ^ j := by positivity
            omega
          have h1 : Nat.testBit 1 (j + 1) = false := by first | exact Nat.testBit_one_succ j | simp [Nat.testBit_one] | simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hd2 : (2 * k + 1) / 2 = k := by omega
          simp [Nat.testBit_lor, h1, hsucc, hd2, hdiv_lor]
  have hfloor4 : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = (((k / 4 : ℕ)) : ℤ) := by
    intro k
    have h1 : 4 * (k / 4) ≤ k := by omega
    have h2 : k < 4 * (k / 4) + 4 := by omega
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1q : (((4 * (k / 4) : ℕ) : ℚ)) ≤ (k : ℚ) := by exact_mod_cast h1
    have h2q : (k : ℚ) < (((4 * (k / 4) + 4 : ℕ) : ℚ)) := by exact_mod_cast h2
    push_cast at h1q h2q
    constructor <;> linarith
  have hround : SequenceMachineLib.roundAway (((Nat.lor 1 n : ℕ) : ℚ) / 4) = (((n + 2) / 4 : ℕ) : ℤ) := by
    have h_eq : (((2 * (n / 2) + 1 : ℕ) : ℚ) / 4 + 1 / 2) = (((2 * (n / 2) + 3 : ℕ) : ℚ) / 4) := by
      push_cast
      ring
    have hdiv_eq : (2 * (n / 2) + 3) / 4 = (n + 2) / 4 := by omega
    rw [hlor n]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity : (0 : ℚ) ≤ (((2 * (n / 2) + 1 : ℕ) : ℚ) / 4))]
    rw [h_eq, hfloor4, hdiv_eq]
  have aux : ∀ N n : ℕ, n < N → P5182596554560112218.a n = (n : ℤ) + (((n + 2) / 4 : ℕ) : ℤ) := by
    intro N
    induction N with
    | zero =>
        intro n hn
        exfalso
        omega
    | succ N ihN =>
        intro n hn
        by_cases hlt5 : n < 5
        · interval_cases n <;> norm_num [P5182596554560112218.a, SequenceMachineLib.rec_of_lt]
        · have hge : 5 ≤ n := by omega
          have hstep : P5182596554560112218.a n = P5182596554560112218.a (n - 1) + P5182596554560112218.a (n - 4) - P5182596554560112218.a (n - 5) := by
            have hlen : ([0, 1, 3, 4, 5] : List ℤ).length ≤ n := by
              simp
              omega
            have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
            have h1 : n - 1 < n := by omega
            have h4 : n - 4 < n := by omega
            have h5 : n - 5 < n := by omega
            simpa [P5182596554560112218.a, h1, h4, h5] using h
          rw [hstep, ihN (n - 1) (by omega), ihN (n - 4) (by omega), ihN (n - 5) (by omega)]
          omega
  have keyn : P5182596554560112218.a n = (n : ℤ) + (((n + 2) / 4 : ℕ) : ℤ) := aux (n + 1) n (by omega)
  have hA : A047207 (n + 1) = P5182596554560112218.a n := by simp [A047207]
  have ha0 : P7258206160794549498.a n = SequenceMachineLib.roundAway (((Nat.lor 1 n : ℕ) : ℚ) / 4) + (n : ℤ) := by first | rfl | simp [P7258206160794549498.a]
  rw [ha0, hround, hA, keyn]
  ring
