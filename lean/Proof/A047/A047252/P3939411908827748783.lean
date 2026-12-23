import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(1, 6*n)/5)` -/
theorem A047252.P3939411908827748783.correct : A047252.P3939411908827748783.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have hlor2 : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hmod0 : (2 * k) % 2 = 0 := by omega
        simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod, hmod0]
    | succ j =>
        have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
          rw [pow_succ]
          have hpos : 0 < (2 : ℕ) ^ j := by positivity
          omega
        have h1 : Nat.testBit 1 (j + 1) = false := by first | exact Nat.testBit_one_succ j | simp [Nat.testBit_one] | simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
        have hd1 : (2 * k) / 2 = k := by omega
        have hd2 : (2 * k + 1) / 2 = k := by omega
        simp [Nat.testBit_lor, h1, hsucc, hd1, hd2, hdiv_lor]
  have h6lor : ∀ k : ℕ, Nat.lor 1 (6 * k) = 6 * k + 1 := by
    intro k
    have h := hlor2 (3 * k)
    have e : 2 * (3 * k) = 6 * k := by ring
    rw [e] at h
    exact h
  have hc : ∀ k : ℕ, P3939411908827748783.a k = SequenceMachineLib.roundAway (((6 * k + 1 : ℕ) : ℚ) / 5) := by
    intro k
    simp only [P3939411908827748783.a, SequenceMachineLib.memo_apply, h6lor k]
  have hshift : ∀ m : ℕ, P3939411908827748783.a (m + 5) = P3939411908827748783.a m + 6 := by
    intro m
    rw [hc (m + 5), hc m]
    unfold SequenceMachineLib.roundAway
    have hnn1 : (0 : ℚ) ≤ (((6 * (m + 5) + 1 : ℕ) : ℚ) / 5) := by positivity
    have hnn2 : (0 : ℚ) ≤ (((6 * m + 1 : ℕ) : ℚ) / 5) := by positivity
    rw [if_pos hnn1, if_pos hnn2]
    have heq : (((6 * (m + 5) + 1 : ℕ) : ℚ) / 5 + 1 / 2) = (((6 * m + 1 : ℕ) : ℚ) / 5 + 1 / 2) + ((6 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
  have hrec_c : ∀ m : ℕ, P3939411908827748783.a (m + 6) = P3939411908827748783.a (m + 5) + P3939411908827748783.a (m + 1) - P3939411908827748783.a m := by
    intro m
    have e : m + 6 = (m + 1) + 5 := by omega
    rw [e, hshift (m + 1), hshift m]
    ring
  have hbrec : ∀ m : ℕ, P1494296195459283499.a (m + 6) = P1494296195459283499.a (m + 5) + P1494296195459283499.a (m + 1) - P1494296195459283499.a m := by
    intro m
    have h := @SequenceMachineLib.rec_of_le ℤ _ [0, 1, 3, 4, 5, 6] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (m + 6) (by have hl : List.length ([0, 1, 3, 4, 5, 6] : List ℤ) = 6 := rfl; omega)
    have d1 : m + 6 - 1 = m + 5 := by omega
    have d5 : m + 6 - 5 = m + 1 := by omega
    have d6 : m + 6 - 6 = m := by omega
    have c1 : m + 5 < m + 6 := by omega
    have c2 : m + 1 < m + 6 := by omega
    have c3 : m < m + 6 := by omega
    simpa [P1494296195459283499.a, d1, d5, d6, c1, c2, c3] using h
  have keyAux : ∀ N n : ℕ, n < N → P3939411908827748783.a n = P1494296195459283499.a n := by
    intro N
    induction N with
    | zero =>
        intro n hn
        exfalso
        omega
    | succ N IH =>
        intro n hn
        by_cases hlt : n < 6
        · interval_cases n <;> norm_num [hc, SequenceMachineLib.roundAway, P1494296195459283499.a, SequenceMachineLib.rec_of_lt, Int.floor_eq_iff]
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 6 := ⟨n - 6, by omega⟩
          rw [hrec_c m, hbrec m, IH (m + 5) (by omega), IH (m + 1) (by omega), IH m (by omega)]
  have hR : A047252 (n + 1) = P1494296195459283499.a n := by
    simp [A047252]
  rw [hR]
  exact keyAux (n + 1) n (by omega)
