import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(or(1, 5*n)+1)/2` -/
theorem A047219.P8770334758113906396.correct : A047219.P8770334758113906396.Spec := by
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
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, h0, h1, h2]
      simp
  have hlor : ∀ n : ℕ, Nat.lor 1 (5 * n) + 1 = 2 * (1 + 5 * n / 2) := by
    intro n
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨k, hk⟩ := hn
      have h5 : 5 * n = 2 * (5 * k) := by omega
      rw [h5, hlor_even (5 * k)]
      omega
    · obtain ⟨k, hk⟩ := hn
      have h5 : 5 * n = 2 * (5 * k + 2) + 1 := by omega
      rw [h5, hlor_odd (5 * k + 2)]
      omega
  have hb0 : P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := 0) (by decide)
    simpa [P1237294872039489274.a] using h
  have hb1 : P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := 1) (by decide)
    simpa [P1237294872039489274.a] using h
  have hb : ∀ n : ℕ, P1237294872039489274.a n = 1 + 5 * n / 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with rfl | rfl
        · norm_num [hb0]
        · norm_num [hb1]
      · have hn2 : 2 ≤ n := by omega
        have hlen : ([1, 3] : List ℕ).length ≤ n := by
          show 2 ≤ n
          omega
        have h := SequenceMachineLib.rec_of_le ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := n) hlen
        have hlt : n - 2 < n := by omega
        have hrec : P1237294872039489274.a n = P1237294872039489274.a (n - 2) + 5 := by
          simpa [P1237294872039489274.a, hlt] using h
        rw [hrec, ih (n - 2) (by omega)]
        omega
  intro n
  simp only [P8770334758113906396.a, A047219, SequenceMachineLib.memo_apply]
  have hn1 : n + 1 - 1 = n := by omega
  try rw [hn1]
  rw [hb n]
  have hq : (((Nat.lor 1 (5 * n) + 1 : ℕ) : ℤ) : ℚ) = (((2 * (1 + 5 * n / 2) : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hlor n
  push_cast at hq
  push_cast
  linarith [hq]
