import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(ratio[or(2, n)])]-1` -/
theorem A047294.P17922958467636564576.correct : A047294.P17922958467636564576.Spec := by
  intro n
  have hlor0 : ∀ k : ℕ, Nat.lor 2 (4 * k) = 4 * k + 2 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have e1 : (4 * k) % 2 = 0 := by omega
      have e2 : (4 * k + 2) % 2 = 0 := by omega
      simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, e1, e2]
    | succ i =>
      cases i with
      | zero =>
        have e1 : (4 * k) / 2 = 2 * k := by omega
        have e2 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
        have e3 : (2 : ℕ) / 2 = 1 := rfl
        have m1 : (2 * k) % 2 = 0 := by omega
        have m2 : (2 * k + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_succ, e1, e2, e3]
        simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, m1, m2]
      | succ i =>
        have e1 : ((4 * k) / 2) / 2 = k := by omega
        have e2 : ((4 * k + 2) / 2) / 2 = k := by omega
        have e3 : ((2 : ℕ) / 2) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, e1, e2, e3]
        simp
  have hlor1 : ∀ k : ℕ, Nat.lor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 1)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have e1 : (4 * k + 1) % 2 = 1 := by omega
      have e2 : (4 * k + 3) % 2 = 1 := by omega
      simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, e1, e2]
    | succ i =>
      cases i with
      | zero =>
        have e1 : (4 * k + 1) / 2 = 2 * k := by omega
        have e2 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
        have e3 : (2 : ℕ) / 2 = 1 := rfl
        have m1 : (2 * k) % 2 = 0 := by omega
        have m2 : (2 * k + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_succ, e1, e2, e3]
        simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, m1, m2]
      | succ i =>
        have e1 : ((4 * k + 1) / 2) / 2 = k := by omega
        have e2 : ((4 * k + 3) / 2) / 2 = k := by omega
        have e3 : ((2 : ℕ) / 2) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, e1, e2, e3]
        simp
  have hlor2 : ∀ k : ℕ, Nat.lor 2 (4 * k + 2) = 4 * k + 2 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 2)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have e1 : (4 * k + 2) % 2 = 0 := by omega
      simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, e1]
    | succ i =>
      cases i with
      | zero =>
        have e1 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
        have e3 : (2 : ℕ) / 2 = 1 := rfl
        have m1 : (2 * k + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_succ, e1, e3]
        simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, m1]
      | succ i =>
        have e1 : ((4 * k + 2) / 2) / 2 = k := by omega
        have e3 : ((2 : ℕ) / 2) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, e1, e3]
        simp
  have hlor3 : ∀ k : ℕ, Nat.lor 2 (4 * k + 3) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 3)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have e1 : (4 * k + 3) % 2 = 1 := by omega
      simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, e1]
    | succ i =>
      cases i with
      | zero =>
        have e1 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
        have e3 : (2 : ℕ) / 2 = 1 := rfl
        have m1 : (2 * k + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_succ, e1, e3]
        simp [Nat.testBit_zero, Nat.bodd, Nat.odd_iff, m1]
      | succ i =>
        have e1 : ((4 * k + 3) / 2) / 2 = k := by omega
        have e3 : ((2 : ℕ) / 2) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, e1, e3]
        simp
  have hf2_0 : ∀ k : ℕ, P17922958467636564576.f2 (4 * k) = 4 * k + 2 := by
    intro k
    simp only [P17922958467636564576.f2, SequenceMachineLib.memo_apply, hlor0 k]
  have hf2_1 : ∀ k : ℕ, P17922958467636564576.f2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    simp only [P17922958467636564576.f2, SequenceMachineLib.memo_apply, hlor1 k]
  have hf2_2 : ∀ k : ℕ, P17922958467636564576.f2 (4 * k + 2) = 4 * k + 2 := by
    intro k
    simp only [P17922958467636564576.f2, SequenceMachineLib.memo_apply, hlor2 k]
  have hf2_3 : ∀ k : ℕ, P17922958467636564576.f2 (4 * k + 3) = 4 * k + 3 := by
    intro k
    simp only [P17922958467636564576.f2, SequenceMachineLib.memo_apply, hlor3 k]
  have hf1_0 : ∀ k : ℕ, P17922958467636564576.f1 (4 * k) = 2 := by
    intro k
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hpos : (0 : ℚ) < 4 * (k : ℚ) + 2 := by positivity
    have hgt : (1 : ℚ) < (4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    have hle : (4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 2) ≤ (2 : ℚ) := by
      rw [div_le_iff₀ hpos]
      linarith
    simp only [P17922958467636564576.f1, SequenceMachineLib.memo_apply, hf2_1 k, hf2_0 k]
    push_cast
    apply le_antisymm
    · rw [Int.ceil_le]
      exact_mod_cast hle
    · have hl := Int.lt_ceil.mpr (show ((1 : ℤ) : ℚ) < (4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 2) by exact_mod_cast hgt)
      omega
  have hf1_1 : ∀ k : ℕ, P17922958467636564576.f1 (4 * k + 1) = 1 := by
    intro k
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hpos : (0 : ℚ) < 4 * (k : ℚ) + 3 := by positivity
    have hgt : (0 : ℚ) < (4 * (k : ℚ) + 2) / (4 * (k : ℚ) + 3) := by positivity
    have hle : (4 * (k : ℚ) + 2) / (4 * (k : ℚ) + 3) ≤ (1 : ℚ) := by
      rw [div_le_iff₀ hpos]
      linarith
    have hnext : P17922958467636564576.f2 (4 * k + 1 + 1) = 4 * k + 2 := by
      have e : 4 * k + 1 + 1 = 4 * k + 2 := by ring
      rw [e]
      exact hf2_2 k
    simp only [P17922958467636564576.f1, SequenceMachineLib.memo_apply, hnext, hf2_1 k]
    push_cast
    apply le_antisymm
    · rw [Int.ceil_le]
      exact_mod_cast hle
    · have hl := Int.lt_ceil.mpr (show ((0 : ℤ) : ℚ) < (4 * (k : ℚ) + 2) / (4 * (k : ℚ) + 3) by exact_mod_cast hgt)
      omega
  have hf1_2 : ∀ k : ℕ, P17922958467636564576.f1 (4 * k + 2) = 2 := by
    intro k
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hpos : (0 : ℚ) < 4 * (k : ℚ) + 2 := by positivity
    have hgt : (1 : ℚ) < (4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    have hle : (4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 2) ≤ (2 : ℚ) := by
      rw [div_le_iff₀ hpos]
      linarith
    have hnext : P17922958467636564576.f2 (4 * k + 2 + 1) = 4 * k + 3 := by
      have e : 4 * k + 2 + 1 = 4 * k + 3 := by ring
      rw [e]
      exact hf2_3 k
    simp only [P17922958467636564576.f1, SequenceMachineLib.memo_apply, hnext, hf2_2 k]
    push_cast
    apply le_antisymm
    · rw [Int.ceil_le]
      exact_mod_cast hle
    · have hl := Int.lt_ceil.mpr (show ((1 : ℤ) : ℚ) < (4 * (k : ℚ) + 3) / (4 * (k : ℚ) + 2) by exact_mod_cast hgt)
      omega
  have hf1_3 : ∀ k : ℕ, P17922958467636564576.f1 (4 * k + 3) = 2 := by
    intro k
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hpos : (0 : ℚ) < 4 * (k : ℚ) + 3 := by positivity
    have hgt : (1 : ℚ) < (4 * (k : ℚ) + 6) / (4 * (k : ℚ) + 3) := by
      rw [lt_div_iff₀ hpos]
      linarith
    have hle : (4 * (k : ℚ) + 6) / (4 * (k : ℚ) + 3) ≤ (2 : ℚ) := by
      rw [div_le_iff₀ hpos]
      linarith
    have hnext : P17922958467636564576.f2 (4 * k + 3 + 1) = 4 * k + 6 := by
      have e : 4 * k + 3 + 1 = 4 * (k + 1) := by ring
      rw [e, hf2_0 (k + 1)]
      ring
    simp only [P17922958467636564576.f1, SequenceMachineLib.memo_apply, hnext, hf2_3 k]
    push_cast
    apply le_antisymm
    · rw [Int.ceil_le]
      exact_mod_cast hle
    · have hl := Int.lt_ceil.mpr (show ((1 : ℤ) : ℚ) < (4 * (k : ℚ) + 6) / (4 * (k : ℚ) + 3) by exact_mod_cast hgt)
      omega
  have hper : ∀ m : ℕ, P17922958467636564576.f1 (m + 4) = P17922958467636564576.f1 m := by
    intro m
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 4 ∧ m = 4 * k + r := ⟨m / 4, m % 4, by omega, by omega⟩
    interval_cases r
    · have e : 4 * k + 0 + 4 = 4 * (k + 1) := by ring
      rw [e]
      simp only [Nat.add_zero]
      rw [hf1_0 (k + 1), hf1_0 k]
    · have e : 4 * k + 1 + 4 = 4 * (k + 1) + 1 := by ring
      rw [e, hf1_1 (k + 1), hf1_1 k]
    · have e : 4 * k + 2 + 4 = 4 * (k + 1) + 2 := by ring
      rw [e, hf1_2 (k + 1), hf1_2 k]
    · have e : 4 * k + 3 + 4 = 4 * (k + 1) + 3 := by ring
      rw [e, hf1_3 (k + 1), hf1_3 k]
  have ha_succ : ∀ t : ℕ, P17922958467636564576.a (t + 1) = P17922958467636564576.a t + P17922958467636564576.f1 (t + 1) := by
    intro t
    simp only [P17922958467636564576.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have hv0 : P17922958467636564576.f1 0 = 2 := by simpa using hf1_0 0
  have hv1 : P17922958467636564576.f1 1 = 1 := by simpa using hf1_1 0
  have hv2 : P17922958467636564576.f1 2 = 2 := by simpa using hf1_2 0
  have hv3 : P17922958467636564576.f1 3 = 2 := by simpa using hf1_3 0
  have hv4 : P17922958467636564576.f1 4 = 2 := by simpa using hf1_0 1
  have hB0 : A047294.P7003508793639367296.a 0 = 1 := by
    unfold A047294.P7003508793639367296.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [(1 : ℤ), 2, 4, 6, 8].length by decide)]
    decide
  have hB1 : A047294.P7003508793639367296.a 1 = 2 := by
    unfold A047294.P7003508793639367296.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < [(1 : ℤ), 2, 4, 6, 8].length by decide)]
    decide
  have hB2 : A047294.P7003508793639367296.a 2 = 4 := by
    unfold A047294.P7003508793639367296.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < [(1 : ℤ), 2, 4, 6, 8].length by decide)]
    decide
  have hB3 : A047294.P7003508793639367296.a 3 = 6 := by
    unfold A047294.P7003508793639367296.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < [(1 : ℤ), 2, 4, 6, 8].length by decide)]
    decide
  have hB4 : A047294.P7003508793639367296.a 4 = 8 := by
    unfold A047294.P7003508793639367296.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (4 : ℕ) < [(1 : ℤ), 2, 4, 6, 8].length by decide)]
    decide
  have hBrec : ∀ n : ℕ, 5 ≤ n → A047294.P7003508793639367296.a n = A047294.P7003508793639367296.a (n - 1) + A047294.P7003508793639367296.a (n - 4) - A047294.P7003508793639367296.a (n - 5) := by
    intro n hn
    have hlen : [(1 : ℤ), 2, 4, 6, 8].length ≤ n := hn
    unfold A047294.P7003508793639367296.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simp [h1, h2, h3]
  have ha0 : P17922958467636564576.a 0 = 1 := by simp [P17922958467636564576.a, hv0]
  have ha1 : P17922958467636564576.a 1 = 2 := by simpa [ha0, hv1] using ha_succ 0
  have ha2 : P17922958467636564576.a 2 = 4 := by simpa [ha1, hv2] using ha_succ 1
  have ha3 : P17922958467636564576.a 3 = 6 := by simpa [ha2, hv3] using ha_succ 2
  have ha4 : P17922958467636564576.a 4 = 8 := by simpa [ha3, hv4] using ha_succ 3
  have hmain : ∀ n : ℕ, P17922958467636564576.a n = A047294.P7003508793639367296.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n
      · rw [ha0, hB0]
      · rw [ha1, hB1]
      · rw [ha2, hB2]
      · rw [ha3, hB3]
      · rw [ha4, hB4]
    · have h5 : 5 ≤ n := by omega
      rw [hBrec n h5, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
      have step1 : P17922958467636564576.a n = P17922958467636564576.a (n - 1) + P17922958467636564576.f1 n := by
        have h := ha_succ (n - 1)
        have e : n - 1 + 1 = n := by omega
        rw [e] at h
        exact h
      have step4 : P17922958467636564576.a (n - 4) = P17922958467636564576.a (n - 5) + P17922958467636564576.f1 (n - 4) := by
        have h := ha_succ (n - 5)
        have e : n - 5 + 1 = n - 4 := by omega
        rw [e] at h
        exact h
      have hper' : P17922958467636564576.f1 n = P17922958467636564576.f1 (n - 4) := by
        have h := hper (n - 4)
        have e : n - 4 + 4 = n := by omega
        rw [e] at h
        exact h
      rw [step1, step4, hper']
      ring
  exact hmain n
