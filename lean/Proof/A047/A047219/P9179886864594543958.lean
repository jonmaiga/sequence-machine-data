import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(1, 5*n)/2)` -/
theorem A047219.P9179886864594543958.correct : A047219.P9179886864594543958.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have h1succ : ∀ j : ℕ, Nat.testBit 1 (j + 1) = false := by
    intro j
    have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
      rw [pow_succ]
      have hpos : 0 < (2 : ℕ) ^ j := by positivity
      omega
    simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  have hlor_even : ∀ m : ℕ, m % 2 = 0 → Nat.lor 1 m = m + 1 := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod : (m + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
    | succ j =>
      have hd : (m + 1) / 2 = m / 2 := by omega
      simp [Nat.testBit_lor, h1succ j, hsucc, hd, hdiv_lor]
  have hlor_odd : ∀ m : ℕ, m % 2 = 1 → Nat.lor 1 m = m := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hm]
    | succ j =>
      simp [Nat.testBit_lor, h1succ j, hsucc, hdiv_lor]
  have hrec : ∀ m : ℕ, 2 ≤ m →
      P1237294872039489274.a m = P1237294872039489274.a (m - 2) + 5 := by
    intro m hm
    have hlen : ([1, 3] : List ℕ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) hlen
    have hlt : m - 2 < m := by omega
    simpa [hlt, P1237294872039489274.a] using h
  have hB0 : P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5)
      (show 0 < ([1, 3] : List ℕ).length by simp)
    simpa [P1237294872039489274.a] using h
  have hB1 : P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5)
      (show 1 < ([1, 3] : List ℕ).length by simp)
    simpa [P1237294872039489274.a] using h
  have hformula : ∀ k : ℕ,
      P1237294872039489274.a (2 * k) = 1 + 5 * k ∧
      P1237294872039489274.a (2 * k + 1) = 3 + 5 * k := by
    intro k
    induction k with
    | zero =>
      simp [hB0, hB1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · have h := hrec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at h
        rw [h, ih1]
        omega
      · have h := hrec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega] at h
        rw [h, ih2]
        omega
  have ha_n : ∀ m : ℕ, P9179886864594543958.a m =
      SequenceMachineLib.roundAway ((Nat.lor 1 (5 * m) : ℚ) / 2) := by
    intro m
    simp [P9179886864594543958.a]
  have hA_n : ∀ m : ℕ, A047219 (m + 1) = ((P1237294872039489274.a m) : ℤ) := by
    intro m
    simp [A047219]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ha_n, hA_n, show k + k = 2 * k by omega, hlor_even (5 * (2 * k)) (by omega), (hformula k).1]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity : (0 : ℚ) ≤ (((5 * (2 * k) + 1 : ℕ) : ℚ) / 2))]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  · rw [ha_n, hA_n, hlor_odd (5 * (2 * k + 1)) (by omega), (hformula k).2]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity : (0 : ℚ) ≤ (((5 * (2 * k + 1) : ℕ) : ℚ) / 2))]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
