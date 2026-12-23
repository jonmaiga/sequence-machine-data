import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 2*n)-ceil(n/4)` -/
theorem A047294.P16284909065683327707.correct : A047294.P16284909065683327707.Spec := by
  intro n
  have hlor : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hm1 : (2 * k) % 2 = 0 := by omega
      have hm2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hm1, hm2]
    | succ i =>
      have h1 : (1 : ℕ) / 2 = 0 := rfl
      have h2 : (2 * k) / 2 = k := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, h1, h2, h3]
      simp
  have hf : ∀ k : ℕ, P16284909065683327707.a k = (2 * (k : ℤ) + 1) - ⌈(k : ℚ) / 4⌉ := by
    intro k
    simp only [P16284909065683327707.a, SequenceMachineLib.memo_apply, hlor k, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hC4 : ∀ k : ℕ, ⌈(((k + 4 : ℕ) : ℚ)) / 4⌉ = ⌈(k : ℚ) / 4⌉ + 1 := by
    intro k
    rw [show (((k + 4 : ℕ) : ℚ)) / 4 = (k : ℚ) / 4 + 1 by push_cast; ring]
    simp
  have hrec : ∀ n : ℕ, 5 ≤ n → P7003508793639367296.a n = P7003508793639367296.a (n - 1) + P7003508793639367296.a (n - 4) - P7003508793639367296.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simp only [P7003508793639367296.a]
    rw [h]
    simp [h1, h4, h5]
  have hmain : ∀ n : ℕ, P16284909065683327707.a n = P7003508793639367296.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 5
      · interval_cases n
        · have h0 : P7003508793639367296.a 0 = 1 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
            simpa [P7003508793639367296.a] using h
          rw [hf 0, h0]
          norm_num
        · have h1 : P7003508793639367296.a 1 = 2 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
            simpa [P7003508793639367296.a] using h
          rw [hf 1, h1]
          norm_num
        · have h2 : P7003508793639367296.a 2 = 4 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
            simpa [P7003508793639367296.a] using h
          rw [hf 2, h2]
          norm_num
        · have h3 : P7003508793639367296.a 3 = 6 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
            simpa [P7003508793639367296.a] using h
          rw [hf 3, h3]
          norm_num
        · have h4 : P7003508793639367296.a 4 = 8 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
            simpa [P7003508793639367296.a] using h
          rw [hf 4, h4]
          norm_num
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hc_n : ⌈(n : ℚ) / 4⌉ = ⌈((n - 4 : ℕ) : ℚ) / 4⌉ + 1 := by
          have h := hC4 (n - 4)
          have e : n - 4 + 4 = n := by omega
          rw [e] at h
          exact h
        have hc_n1 : ⌈((n - 1 : ℕ) : ℚ) / 4⌉ = ⌈((n - 5 : ℕ) : ℚ) / 4⌉ + 1 := by
          have h := hC4 (n - 5)
          have e : n - 5 + 4 = n - 1 := by omega
          rw [e] at h
          exact h
        have hceil : ⌈(n : ℚ) / 4⌉ = ⌈((n - 1 : ℕ) : ℚ) / 4⌉ + ⌈((n - 4 : ℕ) : ℚ) / 4⌉ - ⌈((n - 5 : ℕ) : ℚ) / 4⌉ := by linarith
        have e1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
        have e4 : (((n - 4 : ℕ) : ℤ)) = (n : ℤ) - 4 := by omega
        have e5 : (((n - 5 : ℕ) : ℤ)) = (n : ℤ) - 5 := by omega
        rw [hrec n hn5, ← ih1, ← ih4, ← ih5, hf n, hf (n - 1), hf (n - 4), hf (n - 5), e1, e4, e5]
        linarith
  have hn1 : n + 1 - 1 = n := by omega
  simp only [A047294, hn1]
  exact hmain n
