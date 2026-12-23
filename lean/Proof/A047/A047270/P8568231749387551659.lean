import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 3*n+2)` -/
theorem A047270.P8568231749387551659.correct : A047270.P8568231749387551659.Spec := by
  intro n
  have hb0 : A047270.P15727693448876190263.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) (n := 0) (by decide)
    simpa [A047270.P15727693448876190263.a] using h
  have hb1 : A047270.P15727693448876190263.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) (n := 1) (by decide)
    simpa [A047270.P15727693448876190263.a] using h
  have hstep : ∀ m : ℕ, 2 ≤ m →
      A047270.P15727693448876190263.a m = A047270.P15727693448876190263.a (m - 2) + 6 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) (n := m) (by simpa using hm)
    simp only [A047270.P15727693448876190263.a]
    rw [h]
    simp [show m - 2 < m by omega]
  have hform : ∀ k : ℕ,
      A047270.P15727693448876190263.a (2 * k) = 6 * k + 3 ∧
      A047270.P15727693448876190263.a (2 * k + 1) = 6 * k + 5 := by
    intro k
    induction k with
    | zero => simp [hb0, hb1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · have h := hstep (2 * k + 2) (by omega)
        have e : 2 * k + 2 - 2 = 2 * k := by omega
        rw [e, ih0] at h
        have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e2, h]
        ring
      · have h := hstep (2 * k + 1 + 2) (by omega)
        have e : 2 * k + 1 + 2 - 2 = 2 * k + 1 := by omega
        rw [e, ih1] at h
        have e2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
        rw [e2, h]
        ring
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ t : ℕ, Nat.lor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor] <;> try constructor <;> omega
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * t) / 2 = t := by omega
      have d3 : (2 * t + 1) / 2 = t := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2, d3]
  have hlor_odd : ∀ t : ℕ, Nat.lor 1 (2 * t + 1) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor] <;> try constructor <;> omega
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * t + 1) / 2 = t := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2]
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    simp only [P8568231749387551659.a, A047270, SequenceMachineLib.memo_apply]
    have e1 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [e1, (hform k).1]
    have e2 : 3 * (2 * k) + 2 = 2 * (3 * k + 1) := by ring
    rw [e2, hlor_even (3 * k + 1)]
    push_cast
    ring
  · subst hk
    simp only [P8568231749387551659.a, A047270, SequenceMachineLib.memo_apply]
    have e1 : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    rw [e1, (hform k).2]
    have e2 : 3 * (2 * k + 1) + 2 = 2 * (3 * k + 2) + 1 := by ring
    rw [e2, hlor_odd (3 * k + 2)]
    push_cast
    ring
