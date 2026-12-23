import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2-(2*or(1, n)+n))` -/
theorem A047225.P7761222153093478383.correct : A047225.P7761222153093478383.Spec := by
  unfold P7761222153093478383.Spec A047225
  intro n
  have hb0 : A047225.P18263311134364995427.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ) (fun n a => a (n - 2) + 6) (n := 0) (by decide)
    simpa [A047225.P18263311134364995427.a] using h
  have hb1 : A047225.P18263311134364995427.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ) (fun n a => a (n - 2) + 6) (n := 1) (by decide)
    simpa [A047225.P18263311134364995427.a] using h
  have hb_step : ∀ m : ℕ, 2 ≤ m → A047225.P18263311134364995427.a m = A047225.P18263311134364995427.a (m - 2) + 6 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1] : List ℕ) (fun n a => a (n - 2) + 6) (n := m) (by simpa using hm)
    have hlt : m - 2 < m := by omega
    simpa [A047225.P18263311134364995427.a, hlt] using h
  have hb_even : ∀ k : ℕ, A047225.P18263311134364995427.a (2 * k) = 6 * k := by
    intro k
    induction k with
    | zero => simpa using hb0
    | succ k ih =>
      have e : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e, hb_step (2 * k + 2) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih]
      ring
  have hb_odd : ∀ k : ℕ, A047225.P18263311134364995427.a (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => simpa using hb1
    | succ k ih =>
      have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [e, hb_step ((2 * k + 1) + 2) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih]
      ring
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor] <;> try constructor <;> omega
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2, d3]
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor] <;> try constructor <;> omega
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2, d3]
  simp only [Nat.add_sub_cancel]
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    simp only [P7761222153093478383.a, SequenceMachineLib.memo_apply]
    rw [hlor_even k, hb_even k]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
  · subst hk
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    simp only [P7761222153093478383.a, SequenceMachineLib.memo_apply]
    rw [hlor_odd k, hb_odd k]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
