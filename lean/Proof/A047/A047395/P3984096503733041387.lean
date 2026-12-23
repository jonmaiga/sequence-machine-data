import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(ceil(8*n/3), -2)` -/
theorem A047395.P3984096503733041387.correct : A047395.P3984096503733041387.Spec := by
  intro n
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-2) = ((2 * (m / 2) : ℕ) : ℤ) := by
    intro m
    have hldiff : m.ldiff 1 = 2 * (m / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_ldiff]
        simp
      | succ j =>
        rw [Nat.testBit_ldiff]
        simp only [Nat.testBit_succ]
        have hd : (2 * (m / 2)) / 2 = m / 2 := by omega
        simp [hd]
    have e : Int.land (m : ℤ) (-2) = ((m.ldiff 1 : ℕ) : ℤ) := rfl
    rw [e, hldiff]
  have hF : ∀ n : ℕ, Int.land ⌈8 * ((n : ℚ) / 3)⌉ (-2) =
      (if n % 3 = 0 then 8 * (((n / 3 : ℕ) : ℤ)) else if n % 3 = 1 then 8 * (((n / 3 : ℕ) : ℤ)) + 2 else 8 * (((n / 3 : ℕ) : ℤ)) + 6) := by
    intro n
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 3 * k := ⟨n / 3, by omega⟩
      have hceil : ⌈8 * ((n : ℚ) / 3)⌉ = ((8 * k : ℕ) : ℤ) := by
        rw [Int.ceil_eq_iff, hk]
        push_cast
        constructor <;> linarith
      have hd : n / 3 = k := by omega
      rw [hceil, hland, if_pos h, hd]
      have hd2 : (8 * k) / 2 = 4 * k := by omega
      rw [hd2]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      have hceil : ⌈8 * ((n : ℚ) / 3)⌉ = ((8 * k + 3 : ℕ) : ℤ) := by
        rw [Int.ceil_eq_iff, hk]
        push_cast
        constructor <;> linarith
      have hd : n / 3 = k := by omega
      have h0 : ¬ n % 3 = 0 := by omega
      rw [hceil, hland, if_neg h0, if_pos h, hd]
      have hd2 : (8 * k + 3) / 2 = 4 * k + 1 := by omega
      rw [hd2]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      have hceil : ⌈8 * ((n : ℚ) / 3)⌉ = ((8 * k + 6 : ℕ) : ℤ) := by
        rw [Int.ceil_eq_iff, hk]
        push_cast
        constructor <;> linarith
      have hd : n / 3 = k := by omega
      have h0 : ¬ n % 3 = 0 := by omega
      have h1 : ¬ n % 3 = 1 := by omega
      rw [hceil, hland, if_neg h0, if_neg h1, hd]
      have hd2 : (8 * k + 6) / 2 = 4 * k + 3 := by omega
      rw [hd2]
      push_cast
      ring
  have hstep : ∀ n : ℕ, 4 ≤ n → A047395.P2627764212287270210.a n =
      A047395.P2627764212287270210.a (n - 1) + A047395.P2627764212287270210.a (n - 3) -
        A047395.P2627764212287270210.a (n - 4) := by
    intro n hn
    have hle : ([0, 2, 6, 8] : List ℤ).length ≤ n := by
      simp
      omega
    have hrec := SequenceMachineLib.rec_of_le ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
    simp only [A047395.P2627764212287270210.a]
    rw [hrec]
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simp [h1, h3, h4]
  have hmain : ∀ n : ℕ, A047395.P2627764212287270210.a n =
      (if n % 3 = 0 then 8 * (((n / 3 : ℕ) : ℤ)) else if n % 3 = 1 then 8 * (((n / 3 : ℕ) : ℤ)) + 2 else 8 * (((n / 3 : ℕ) : ℤ)) + 6) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hn with rfl | rfl | rfl | rfl <;>
          norm_num [A047395.P2627764212287270210.a, SequenceMachineLib.rec_of_lt]
      · have hn : 4 ≤ n := by omega
        rw [hstep n hn, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h
        · have e1 : (n - 1) % 3 = 2 := by omega
          have e3 : (n - 3) % 3 = 0 := by omega
          have e4 : (n - 4) % 3 = 2 := by omega
          have d1 : (((n - 1) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 1 := by omega
          have d3 : (((n - 3) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 1 := by omega
          have d4 : (((n - 4) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 2 := by omega
          simp [e1, e3, e4, h, d1, d3, d4] <;> ring
        · have e1 : (n - 1) % 3 = 0 := by omega
          have e3 : (n - 3) % 3 = 1 := by omega
          have e4 : (n - 4) % 3 = 0 := by omega
          have d1 : (((n - 1) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) := by omega
          have d3 : (((n - 3) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 1 := by omega
          have d4 : (((n - 4) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 1 := by omega
          simp [e1, e3, e4, h, d1, d3, d4] <;> ring
        · have e1 : (n - 1) % 3 = 1 := by omega
          have e3 : (n - 3) % 3 = 2 := by omega
          have e4 : (n - 4) % 3 = 1 := by omega
          have d1 : (((n - 1) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) := by omega
          have d3 : (((n - 3) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 1 := by omega
          have d4 : (((n - 4) / 3 : ℕ) : ℤ) = (((n / 3 : ℕ) : ℤ)) - 1 := by omega
          simp [e1, e3, e4, h, d1, d3, d4] <;> ring
  simp only [A047395.P3984096503733041387.a, A047395, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hF n, hmain n]
