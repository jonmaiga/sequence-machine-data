import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(3, 6*n)/2)` -/
theorem A047235.P5954010902947126171.correct : A047235.P5954010902947126171.Spec := by
  have hb0 : P5560758299185322021.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2] (fun n a => (6 * n : ℤ) - a (n - 1)) (n := 0) (by decide)
    simp only [P5560758299185322021.a]
    simp [h]
  have hb_succ : ∀ m : ℕ, 1 ≤ m → P5560758299185322021.a m = (6 * (m : ℤ)) - P5560758299185322021.a (m - 1) := by
    intro m hm
    have hm1 : m - 1 < m := by omega
    have hlen : [2].length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2] (fun n a => (6 * n : ℤ) - a (n - 1)) hlen
    simp only [P5560758299185322021.a]
    rw [h]
    simp [hm1]
  have Hb : ∀ n : ℕ, P5560758299185322021.a n = 3 * (n : ℤ) + 2 - ((n % 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases (by omega : n = 0 ∨ 0 < n) with rfl | hn
      · rw [hb0]
        simp
      · rw [hb_succ n hn, ih (n - 1) (by omega)]
        omega
  have Hceil : ∀ n : ℕ, P5954010902947126171.a n = 3 * (n : ℤ) + 2 - ((n % 2 : ℕ) : ℤ) := by
    intro n
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hr | hr
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
      have hlor : Nat.lor 3 (6 * (2 * k)) = 6 * (2 * k) + 3 := by
        apply Nat.eq_of_testBit_eq
        intro i
        change ((3 : ℕ) ||| (6 * (2 * k))).testBit i = (6 * (2 * k) + 3).testBit i
        rw [Nat.testBit_lor]
        cases i with
        | zero =>
          have e : 6 * (2 * k) + 3 = 2 * (6 * k + 1) + 1 := by ring
          rw [e]
          simp [Nat.testBit_zero]
        | succ i =>
          cases i with
          | zero =>
            have e : (6 * (2 * k) + 3) / 2 = 2 * (3 * k) + 1 := by omega
            have e2 : (6 * (2 * k)) / 2 = 6 * k := by omega
            simp only [Nat.testBit_succ, e, e2]
            simp [Nat.testBit_zero]
          | succ j =>
            have e1 : (6 * (2 * k)) / 2 / 2 = 3 * k := by omega
            have e2 : (6 * (2 * k) + 3) / 2 / 2 = 3 * k := by omega
            simp only [Nat.testBit_succ, e1, e2]
            simp
      simp only [P5954010902947126171.a, SequenceMachineLib.memo_apply, hlor]
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hmod]
      push_cast
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have hlor : Nat.lor 3 (6 * (2 * k + 1)) = 6 * (2 * k + 1) + 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        change ((3 : ℕ) ||| (6 * (2 * k + 1))).testBit i = (6 * (2 * k + 1) + 1).testBit i
        rw [Nat.testBit_lor]
        cases i with
        | zero =>
          have e : 6 * (2 * k + 1) + 1 = 2 * (6 * k + 3) + 1 := by ring
          rw [e]
          simp [Nat.testBit_zero]
        | succ i =>
          cases i with
          | zero =>
            have e : (6 * (2 * k + 1) + 1) / 2 = 2 * (3 * k + 1) + 1 := by omega
            have e2 : (6 * (2 * k + 1)) / 2 = 6 * k + 3 := by omega
            simp only [Nat.testBit_succ, e, e2]
            simp [Nat.testBit_zero]
          | succ j =>
            have e1 : (6 * (2 * k + 1)) / 2 / 2 = 3 * k + 1 := by omega
            have e2 : (6 * (2 * k + 1) + 1) / 2 / 2 = 3 * k + 1 := by omega
            simp only [Nat.testBit_succ, e1, e2]
            simp
      simp only [P5954010902947126171.a, SequenceMachineLib.memo_apply, hlor]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [hmod]
      push_cast
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [A047235, hn1]
  rw [Hceil n, Hb n]
