import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(2*n, 3)+n` -/
theorem A047230.P3598111429050756082.correct : A047230.P3598111429050756082.Spec := by
  intro n
  have hlor_even : ∀ t : ℕ, Nat.lor (2 * (2 * t)) 3 = 2 * (2 * t) + 3 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 * (2 * t)) ||| (3 : ℕ)).testBit i = (2 * (2 * t) + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        cases i with
        | zero =>
            have h1 : (2 * (2 * t)) / 2 = 2 * t := by omega
            have h2 : (2 * (2 * t) + 3) / 2 = 2 * t + 1 := by omega
            have h3 : (3 : ℕ) / 2 = 1 := by omega
            simp only [Nat.testBit_succ, h1, h2, h3]
            simp [Nat.testBit_zero]
        | succ i =>
            have h1 : (2 * (2 * t)) / 2 / 2 = t := by omega
            have h2 : (2 * (2 * t) + 3) / 2 / 2 = t := by omega
            have h3 : (3 : ℕ) / 2 / 2 = 0 := by omega
            simp only [Nat.testBit_succ, h1, h2, h3]
            simp
  have hlor_odd : ∀ t : ℕ, Nat.lor (2 * (2 * t + 1)) 3 = 2 * (2 * t + 1) + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 * (2 * t + 1)) ||| (3 : ℕ)).testBit i = (2 * (2 * t + 1) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        cases i with
        | zero =>
            have h1 : (2 * (2 * t + 1)) / 2 = 2 * t + 1 := by omega
            have h2 : (2 * (2 * t + 1) + 1) / 2 = 2 * t + 1 := by omega
            have h3 : (3 : ℕ) / 2 = 1 := by omega
            simp only [Nat.testBit_succ, h1, h2, h3]
            simp [Nat.testBit_zero]
        | succ i =>
            have h1 : (2 * (2 * t + 1)) / 2 / 2 = t := by omega
            have h2 : (2 * (2 * t + 1) + 1) / 2 / 2 = t := by omega
            have h3 : (3 : ℕ) / 2 / 2 = 0 := by omega
            simp only [Nat.testBit_succ, h1, h2, h3]
            simp
  have hB0 : P12586353145580073766.a 0 = 3 := by
    simp only [P12586353145580073766.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hrec : ∀ n : ℕ, 1 ≤ n →
      P12586353145580073766.a n = (6 * (n + 1) : ℤ) - P12586353145580073766.a (n - 1) - 5 := by
    intro n hn
    simp only [P12586353145580073766.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega]
  have hrec_succ : ∀ n : ℕ,
      P12586353145580073766.a (n + 1) = (6 * ((n + 1) + 1) : ℤ) - P12586353145580073766.a n - 5 := by
    intro n
    have h := hrec (n + 1) (by omega)
    simpa using h
  have key : ∀ t : ℕ,
      P12586353145580073766.a (2 * t) = 6 * (t : ℤ) + 3 ∧
      P12586353145580073766.a (2 * t + 1) = 6 * (t : ℤ) + 4 := by
    intro t
    induction t with
    | zero =>
        constructor
        · simpa using hB0
        · have h1 := hrec_succ 0
          rw [hB0] at h1
          simpa using h1
    | succ t ih =>
        obtain ⟨ih0, ih1⟩ := ih
        have heven : P12586353145580073766.a (2 * t + 2) = 6 * (t : ℤ) + 9 := by
          have h := hrec_succ (2 * t + 1)
          rw [show (2 * t + 1) + 1 = 2 * t + 2 by ring, ih1] at h
          rw [h]
          push_cast
          ring
        have hodd : P12586353145580073766.a (2 * t + 3) = 6 * (t : ℤ) + 10 := by
          have h := hrec_succ (2 * t + 2)
          rw [show (2 * t + 2) + 1 = 2 * t + 3 by ring, heven] at h
          rw [h]
          push_cast
          ring
        constructor
        · rw [show 2 * (t + 1) = 2 * t + 2 by ring, heven]
          push_cast
          ring
        · rw [show 2 * (t + 1) + 1 = 2 * t + 3 by ring, hodd]
          push_cast
          ring
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with hn | hn
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
    have hk := (key t).1
    have hR : A047230 (2 * t + 1) = P12586353145580073766.a (2 * t) := by
      simp only [A047230, Nat.add_sub_cancel]
    simp only [P3598111429050756082.a, SequenceMachineLib.memo_apply]
    rw [hlor_even t, hR, hk]
    push_cast
    ring
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    have hk := (key t).2
    have hR : A047230 (2 * t + 1 + 1) = P12586353145580073766.a (2 * t + 1) := by
      simp only [A047230, Nat.add_sub_cancel]
    simp only [P3598111429050756082.a, SequenceMachineLib.memo_apply]
    rw [hlor_odd t, hR, hk]
    push_cast
    ring
