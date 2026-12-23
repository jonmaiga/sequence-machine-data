import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-round(or(1, n)/4)` -/
theorem A047371.P1480532884955676232.correct : A047371.P1480532884955676232.Spec := by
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
  have hR : ∀ m : ℕ, SequenceMachineLib.roundAway ((m : ℚ) / 4) = (((m + 2) / 4 : ℕ) : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    have hnonneg : (0 : ℚ) ≤ (m : ℚ) / 4 := by positivity
    rw [if_pos hnonneg, Int.floor_eq_iff]
    have hdiv := Nat.div_add_mod (m + 2) 4
    have hmod : (m + 2) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hdivQ : (4 : ℚ) * (((m + 2) / 4 : ℕ) : ℚ) + (((m + 2) % 4 : ℕ) : ℚ) = (m : ℚ) + 2 := by
      exact_mod_cast hdiv
    have hmodQ : (((m + 2) % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hmod
    have hmod0 : (0 : ℚ) ≤ (((m + 2) % 4 : ℕ) : ℚ) := by positivity
    have hcastQ : ((((m + 2) / 4 : ℕ) : ℤ) : ℚ) = (((m + 2) / 4 : ℕ) : ℚ) := by simp only [Int.cast_natCast]
    rw [hcastQ]
    constructor <;> linarith
  have hf : ∀ n : ℕ, P1480532884955676232.a n = (2 * (n : ℤ)) - (((Nat.lor 1 n + 2) / 4 : ℕ) : ℤ) := by
    intro n
    simp only [P1480532884955676232.a, SequenceMachineLib.memo_apply]
    rw [hR (Nat.lor 1 n)]
  have hb0 : P266571998249854504.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [P266571998249854504.a] using h
  have hb1 : P266571998249854504.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [P266571998249854504.a] using h
  have hb2 : P266571998249854504.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [P266571998249854504.a] using h
  have hb3 : P266571998249854504.a 3 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [P266571998249854504.a] using h
  have hb4 : P266571998249854504.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [P266571998249854504.a] using h
  have hA : ∀ m : ℕ, A047371 (m + 1) = P266571998249854504.a m := by
    intro m
    simp only [A047371, Nat.add_sub_cancel]
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  rw [hf n, hA n]
  have ihb : ∀ m : ℕ, m < n → P266571998249854504.a m = (2 * (m : ℤ)) - (((Nat.lor 1 m + 2) / 4 : ℕ) : ℤ) := by
    intro m hm
    rw [← hA m, ← hf m]
    exact (ih m hm).symm
  by_cases hn : n < 5
  · interval_cases n <;> simp only [hb0, hb1, hb2, hb3, hb4] <;> decide
  · have hn5 : 5 ≤ n := by omega
    have hlt1 : n - 1 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have hlt5 : n - 5 < n := by omega
    have hrec : P266571998249854504.a n = P266571998249854504.a (n - 1) + P266571998249854504.a (n - 4) - P266571998249854504.a (n - 5) := by
      have h := @SequenceMachineLib.rec_of_le ℤ _ [(0 : ℤ), 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n (by simpa using hn5)
      simpa [P266571998249854504.a, hlt1, hlt4, hlt5] using h
    rw [hrec, ihb (n - 1) hlt1, ihb (n - 4) hlt4, ihb (n - 5) hlt5]
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      have hk2 : n = 2 * k := by omega
      have hLn : Nat.lor 1 n = n + 1 := by
        rw [hk2, hlor_even k]
      have hLn1 : Nat.lor 1 (n - 1) = n - 1 := by
        have e : n - 1 = 2 * (k - 1) + 1 := by omega
        rw [e, hlor_odd (k - 1)]
      have hLn4 : Nat.lor 1 (n - 4) = n - 4 + 1 := by
        have e : n - 4 = 2 * (k - 2) := by omega
        rw [e, hlor_even (k - 2)]
      have hLn5 : Nat.lor 1 (n - 5) = n - 5 := by
        have e : n - 5 = 2 * (k - 3) + 1 := by omega
        rw [e, hlor_odd (k - 3)]
      rw [hLn, hLn1, hLn4, hLn5]
      omega
    · obtain ⟨k, hk⟩ := ho
      have hLn : Nat.lor 1 n = n := by
        rw [hk, hlor_odd k]
      have hLn1 : Nat.lor 1 (n - 1) = n - 1 + 1 := by
        have e : n - 1 = 2 * k := by omega
        rw [e, hlor_even k]
      have hLn4 : Nat.lor 1 (n - 4) = n - 4 := by
        have e : n - 4 = 2 * (k - 2) + 1 := by omega
        rw [e, hlor_odd (k - 2)]
      have hLn5 : Nat.lor 1 (n - 5) = n - 5 + 1 := by
        have e : n - 5 = 2 * (k - 2) := by omega
        rw [e, hlor_even (k - 2)]
      rw [hLn, hLn1, hLn4, hLn5]
      omega
