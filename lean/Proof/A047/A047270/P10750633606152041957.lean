import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, n+2)+n+n` -/
theorem A047270.P10750633606152041957.correct : A047270.P10750633606152041957.Spec := by
  intro n
  have hb0 : P15727693448876190263.a 0 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [3, 5] (fun n a => a (n - 2) + 6) 0 (by decide)
    simpa [P15727693448876190263.a] using h
  have hb1 : P15727693448876190263.a 1 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [3, 5] (fun n a => a (n - 2) + 6) 1 (by decide)
    simpa [P15727693448876190263.a] using h
  have hrec : ∀ m : ℕ, 2 ≤ m → P15727693448876190263.a m = P15727693448876190263.a (m - 2) + 6 := by
    intro m hm
    have hlen : ([3, 5] : List ℕ).length ≤ m := by simpa using hm
    have h := @SequenceMachineLib.rec_of_le ℕ _ [3, 5] (fun n a => a (n - 2) + 6) m hlen
    have hlt : m - 2 < m := by omega
    simpa [P15727693448876190263.a, hlt] using h
  have hb : ∀ k : ℕ, P15727693448876190263.a (2 * k) = 3 + 6 * k ∧ P15727693448876190263.a (2 * k + 1) = 5 + 6 * k := by
    intro k
    induction k with
    | zero =>
        constructor
        · simpa using hb0
        · simpa using hb1
    | succ k ih =>
        constructor
        · have h := hrec (2 * (k + 1)) (by omega)
          have e : 2 * (k + 1) - 2 = 2 * k := by omega
          rw [e, ih.1] at h
          rw [h]
          ring
        · have h := hrec (2 * (k + 1) + 1) (by omega)
          have e : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
          rw [e, ih.2] at h
          rw [h]
          ring
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hex : (∃ k : ℕ, n = 2 * k) ∨ (∃ k : ℕ, n = 2 * k + 1) := by
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h
    · exact Or.inl ⟨n / 2, by omega⟩
    · exact Or.inr ⟨n / 2, by omega⟩
  rcases hex with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    simp only [P10750633606152041957.a, A047270, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have e1 : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [e1, hlor_even (k + 1), (hb k).1]
    push_cast
    ring
  · subst hk
    simp only [P10750633606152041957.a, A047270, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have e1 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e1, hlor_odd (k + 1), (hb k).2]
    push_cast
    ring
