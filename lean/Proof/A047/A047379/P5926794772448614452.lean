import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n-∑[char[or(3, n)]]+n` -/
theorem A047379.P5926794772448614452.correct : A047379.P5926794772448614452.Spec := by
  intro n
  have hbit : ∀ (m i : ℕ), m.testBit i = true ↔ (m / 2 ^ i) % 2 ≠ 0 := by
    intro m i
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega
  have hmod_lor : ∀ j, (Nat.lor 3 j) % 4 = 3 := by
    intro j
    have ht30 : Nat.testBit 3 0 = true := by decide
    have ht31 : Nat.testBit 3 1 = true := by decide
    have ht0 : (Nat.lor 3 j).testBit 0 = true := by simp [Nat.testBit_lor, ht30]
    have ht1 : (Nat.lor 3 j).testBit 1 = true := by simp [Nat.testBit_lor, ht31]
    have ht0n : (Nat.lor 3 j) % 2 = 1 := by
      have h := (hbit (Nat.lor 3 j) 0).mp ht0
      simp only [pow_zero, Nat.div_one] at h
      omega
    have ht1n : ((Nat.lor 3 j) / 2) % 2 = 1 := by
      have h := (hbit (Nat.lor 3 j) 1).mp ht1
      simp only [pow_one] at h
      omega
    omega
  have hshift : ∀ q t, (4 * q).testBit (t + 2) = q.testBit t := by
    intro q t
    rw [Bool.eq_iff_iff, hbit, hbit]
    have hdiv : (4 * q) / 2 ^ (t + 2) = q / 2 ^ t := by
      have hden : (2 : ℕ) ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
      have h4 : (4 * q) / 4 = q := by omega
      rw [hden, ← Nat.div_div_eq_div_mul, h4]
    rw [hdiv]
  have htest3 : ∀ t, Nat.testBit 3 (t + 2) = false := by
    intro t
    have hlt : 3 < 2 ^ (t + 2) := by
      have hpos : 0 < 2 ^ t := pow_pos (by norm_num) t
      have heq : (2 : ℕ) ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
      omega
    have hdiv0 : 3 / 2 ^ (t + 2) = 0 := Nat.div_eq_of_lt hlt
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
  have hlor_div : ∀ q, (Nat.lor 3 (4 * q)) / 4 = q := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro t
    have e1 : ((Nat.lor 3 (4 * q)) / 4).testBit t = (Nat.lor 3 (4 * q)).testBit (t + 2) := by
      rw [Bool.eq_iff_iff, hbit, hbit]
      have hden : (4 : ℕ) * 2 ^ t = 2 ^ (t + 2) := by rw [pow_add]; ring
      have hdiv : ((Nat.lor 3 (4 * q)) / 4) / 2 ^ t = (Nat.lor 3 (4 * q)) / 2 ^ (t + 2) := by
        rw [Nat.div_div_eq_div_mul, hden]
      rw [hdiv]
    have e2 : (Nat.lor 3 (4 * q)).testBit (t + 2) = q.testBit t := by
      simp [Nat.testBit_lor, htest3, hshift]
    rw [e1, e2]
  have hchar : ∀ k, (∃ j, Nat.lor 3 j = k) ↔ k % 4 = 3 := by
    intro k
    constructor
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact hmod_lor j
    · intro hk
      refine ⟨k - 3, ?_⟩
      have hk4 : k - 3 = 4 * (k / 4) := by omega
      have hdiv : (Nat.lor 3 (k - 3)) / 4 = k / 4 := by
        rw [hk4]
        exact hlor_div (k / 4)
      have hmod := hmod_lor (k - 3)
      omega
  have hf2 : ∀ j, P5926794772448614452.f2 j = Nat.lor 3 j := by
    intro j
    simp only [P5926794772448614452.f2, SequenceMachineLib.memo_apply]
  have hf1 : ∀ k, P5926794772448614452.f1 k = if k % 4 = 3 then 1 else 0 := by
    intro k
    have hiff : (∃ j, P5926794772448614452.f2 j = k) ↔ k % 4 = 3 := by
      simp_rw [hf2]
      exact hchar k
    by_cases hk : k % 4 = 3
    · have hex : ∃ j, P5926794772448614452.f2 j = k := hiff.mpr hk
      simp [P5926794772448614452.f1, hex, hk]
    · have hnex : ¬ ∃ j, P5926794772448614452.f2 j = k := fun h => hk (hiff.mp h)
      simp [P5926794772448614452.f1, hnex, hk]
  have hsum : ∀ m, (∑ j ∈ Finset.range (m + 1), P5926794772448614452.f1 j) = (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp [hf1]
    | succ m IH =>
      rw [Finset.sum_range_succ, IH, hf1]
      split_ifs <;> omega
  have ha : P5926794772448614452.a n =
      (n : ℤ) - (((n + 1) / 4 : ℕ) : ℤ) + (n : ℤ) := by
    simp only [P5926794772448614452.a, SequenceMachineLib.memo_apply, hsum n]
  rw [ha]
  simp only [A047379, P17549480005259058231.a, SequenceMachineLib.memo_apply,
    show n + 1 - 1 = n by omega]
  have hnm : n + 1 = 4 * ((n + 1) / 4) + (n + 1) % 4 := by omega
  have hnmq : (n : ℚ) + 1 = 4 * (((n + 1) / 4 : ℕ) : ℚ) + (((n + 1) % 4 : ℕ) : ℚ) := by
    exact_mod_cast hnm
  have hrle : (((n + 1) % 4 : ℕ) : ℚ) ≤ 3 := by
    have hle : (n + 1) % 4 ≤ 3 := by omega
    exact_mod_cast hle
  have hr0 : (0 : ℚ) ≤ (((n + 1) % 4 : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le _
  symm
  rw [Int.floor_eq_iff]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
  refine ⟨?_, ?_⟩ <;> linarith [hnmq, hrle, hr0]
