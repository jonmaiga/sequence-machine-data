import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lcm(2, or(1, n))+n` -/
theorem A047243.P1962833383934672867.correct : A047243.P1962833383934672867.Spec := by
  have hb0 : P5660519100337839406.a 0 = 2 := by
    have hrec := SequenceMachineLib.rec_of_lt [2, 3] (fun n a => a (n - 2) + 6) (show 0 < [2, 3].length by decide)
    simpa [P5660519100337839406.a] using hrec
  have hb1 : P5660519100337839406.a 1 = 3 := by
    have hrec := SequenceMachineLib.rec_of_lt [2, 3] (fun n a => a (n - 2) + 6) (show 1 < [2, 3].length by decide)
    simpa [P5660519100337839406.a] using hrec
  have hb_step : ∀ n, 2 ≤ n → P5660519100337839406.a n = P5660519100337839406.a (n - 2) + 6 := by
    intro n hn
    have hlen : [2, 3].length ≤ n := hn
    have hrec := SequenceMachineLib.rec_of_le [2, 3] (fun n a => a (n - 2) + 6) hlen
    simp only [P5660519100337839406.a]
    rw [hrec]
    simp [show n - 2 < n by omega]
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
        have hm : (2 * k + 1) % 2 = 1 := by omega
        have ho : Odd (2 * k + 1) := ⟨k, by ring⟩
        simp [Nat.testBit_zero, hm, ho]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hcop : ∀ k : ℕ, Nat.Coprime 2 (2 * k + 1) := by
    intro k
    have hd1 : Nat.gcd 2 (2 * k + 1) ∣ 2 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
    have h2k : (2 : ℕ) ∣ 2 * k := ⟨k, by ring⟩
    have hd3 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k := dvd_trans hd1 h2k
    have hd4 : Nat.gcd 2 (2 * k + 1) ∣ 1 := by
      have h := Nat.dvd_sub hd2 hd3
      have e : 2 * k + 1 - 2 * k = 1 := by omega
      rwa [e] at h
    exact Nat.dvd_one.mp hd4
  have hf_even : ∀ k : ℕ, P1962833383934672867.a (2 * k) = 6 * k + 2 := by
    intro k
    simp only [P1962833383934672867.a, SequenceMachineLib.memo_apply]
    rw [hlor_even k, Nat.Coprime.lcm_eq_mul (hcop k)]
    ring
  have hf_odd : ∀ k : ℕ, P1962833383934672867.a (2 * k + 1) = 6 * k + 3 := by
    intro k
    simp only [P1962833383934672867.a, SequenceMachineLib.memo_apply]
    rw [hlor_odd k, Nat.Coprime.lcm_eq_mul (hcop k)]
    ring
  have hstep : ∀ m : ℕ, P1962833383934672867.a (m + 2) = P1962833383934672867.a m + 6 := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m = 2 * k := by omega
      have hm2 : m + 2 = 2 * (k + 1) := by omega
      rw [hm2, hm, hf_even (k + 1), hf_even k]
      ring
    · have hm2 : m + 2 = 2 * (k + 1) + 1 := by omega
      rw [hm2, hk, hf_odd (k + 1), hf_odd k]
      ring
  have ha0 : P1962833383934672867.a 0 = 2 := by
    simp only [P1962833383934672867.a, SequenceMachineLib.memo_apply]
    decide
  have ha1 : P1962833383934672867.a 1 = 3 := by
    simp only [P1962833383934672867.a, SequenceMachineLib.memo_apply]
    decide
  have main : ∀ n : ℕ, P1962833383934672867.a n = P5660519100337839406.a n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : 2 ≤ n
    · have ih2 := ih (n - 2) (by omega)
      have hleft : P1962833383934672867.a n = P1962833383934672867.a (n - 2) + 6 := by
        have h := hstep (n - 2)
        have e : n - 2 + 2 = n := by omega
        rwa [e] at h
      rw [hleft, ih2, hb_step n hn]
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [ha0, hb0]
      · rw [ha1, hb1]
  intro n
  have h := main n
  simp only [A047243, Nat.add_sub_cancel]
  rw [h]
