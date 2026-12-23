import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lcm(2, or(1, n))+n+2` -/
theorem A047257.P2917846070096836809.correct : A047257.P2917846070096836809.Spec := by
  intro n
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
  have hcop : ∀ k : ℕ, Nat.Coprime 2 (2 * k + 1) := by
    intro k
    have hd1 : Nat.gcd 2 (2 * k + 1) ∣ 2 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
    have hdvd_mul : 2 ∣ 2 * k := ⟨k, by ring⟩
    have hd3 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k := dvd_trans hd1 hdvd_mul
    have hd4 : Nat.gcd 2 (2 * k + 1) ∣ 1 := by
      have h := Nat.dvd_sub hd2 hd3
      have e : 2 * k + 1 - 2 * k = 1 := by omega
      rwa [e] at h
    exact Nat.dvd_one.mp hd4
  simp only [P2917846070096836809.a, A047257, P17360872395196729872.a, SequenceMachineLib.memo_apply]
  have hm : n + 1 - 1 = n := by omega
  rw [hm]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    rw [hlor_even k, Nat.Coprime.lcm_eq_mul (hcop k)]
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      simp
    rw [hpow]
    push_cast
    ring
  · subst hk
    rw [hlor_odd k, Nat.Coprime.lcm_eq_mul (hcop k)]
    have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e, pow_mul]
      simp
    rw [hpow]
    push_cast
    ring
