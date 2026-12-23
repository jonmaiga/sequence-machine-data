import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(xor(1, 2*n)+(n+2)/3)` -/
theorem A047290.P3643004628382003710.correct : A047290.P3643004628382003710.Spec := by
  intro n
  have hx : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    change (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor]
      simp [Nat.testBit, show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega] <;> omega
    | succ i =>
      rw [Nat.testBit_xor]
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, h1, h2]
  have hform : ∀ k : ℕ, P3643004628382003710.a k = (((7 * k + 5) / 3 : ℕ) : ℤ) := by
    intro k
    simp only [P3643004628382003710.a, SequenceMachineLib.memo_apply]
    rw [hx k]
    have heq : ((2 * k + 1 : ℕ) : ℚ) + ((k : ℚ) + 2) / 3 = ((7 * k + 5 : ℕ) : ℚ) / 3 := by
      push_cast
      ring
    rw [heq, Int.floor_eq_iff]
    have hle : 3 * ((7 * k + 5) / 3) ≤ 7 * k + 5 := by omega
    have hlt : 7 * k + 5 < 3 * ((7 * k + 5) / 3 + 1) := by omega
    constructor
    · have hleQ : ((3 * ((7 * k + 5) / 3) : ℕ) : ℚ) ≤ ((7 * k + 5 : ℕ) : ℚ) := by exact_mod_cast hle
      push_cast at hleQ
      simp only [Int.cast_natCast]
      push_cast
      linarith
    · have hltQ : ((7 * k + 5 : ℕ) : ℚ) < ((3 * ((7 * k + 5) / 3 + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
      push_cast at hltQ
      simp only [Int.cast_natCast]
      push_cast
      linarith
  have h0 : P11639142767701479755.a 0 = 1 := by
    simp only [P11639142767701479755.a]
    rw [SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have h1 : P11639142767701479755.a 1 = 4 := by
    simp only [P11639142767701479755.a]
    rw [SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have h2 : P11639142767701479755.a 2 = 6 := by
    simp only [P11639142767701479755.a]
    rw [SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have h3 : P11639142767701479755.a 3 = 8 := by
    simp only [P11639142767701479755.a]
    rw [SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have hstep : ∀ m : ℕ, 4 ≤ m → P11639142767701479755.a m = P11639142767701479755.a (m - 1) + P11639142767701479755.a (m - 3) - P11639142767701479755.a (m - 4) := by
    intro m hm
    simp only [P11639142767701479755.a]
    rw [SequenceMachineLib.rec_of_le ([1, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hm)]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hA : ∀ k : ℕ, A047290 (k + 1) = P11639142767701479755.a k := by
    intro k
    have hk : k + 1 - 1 = k := by omega
    simp only [A047290, hk]
  rw [hA n]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · rw [hform 0, h0]; norm_num
      · rw [hform 1, h1]; norm_num
      · rw [hform 2, h2]; norm_num
      · rw [hform 3, h3]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [hform (m + 4), hstep (m + 4) (by omega)]
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [← ih (m + 3) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega), hform (m + 3), hform (m + 1), hform m]
      have e1 : (7 * (m + 4) + 5) / 3 = m / 3 + (2 * m + 11) := by omega
      have e2 : (7 * m + 5) / 3 = (m + 2) / 3 + (2 * m + 1) := by omega
      have e3 : (7 * (m + 3) + 5) / 3 = (m + 2) / 3 + (2 * m + 8) := by omega
      have e4 : (7 * (m + 1) + 5) / 3 = m / 3 + (2 * m + 4) := by omega
      have hnat : (7 * (m + 4) + 5) / 3 + (7 * m + 5) / 3 = (7 * (m + 3) + 5) / 3 + (7 * (m + 1) + 5) / 3 := by
        rw [e1, e2, e3, e4]
        omega
      have hint : (((7 * (m + 4) + 5) / 3 : ℕ) : ℤ) + (((7 * m + 5) / 3 : ℕ) : ℤ) = (((7 * (m + 3) + 5) / 3 : ℕ) : ℤ) + (((7 * (m + 1) + 5) / 3 : ℕ) : ℤ) := by exact_mod_cast hnat
      linarith
