import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(xor(1, 7*n)/4)` -/
theorem A047392.P5431432811932138398.correct : A047392.P5431432811932138398.Spec := by
  intro n
  have hf : ∀ m : ℕ, ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : m / 4 * 4 ≤ m := Nat.div_mul_le_self m 4
    have h2 : m < (m / 4 + 1) * 4 := by omega
    have h1q : (((m / 4 : ℕ) : ℤ) : ℚ) * 4 ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < ((((m / 4 : ℕ) : ℤ) : ℚ) + 1) * 4 := by exact_mod_cast h2
    constructor
    · linarith
    · linarith
  have xor_even : ∀ m : ℕ, m % 2 = 0 → Nat.xor 1 m = m + 1 := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ^^^ m) i = Nat.testBit (m + 1) i
    rw [Nat.testBit_xor]
    by_cases hi : i = 0
    · subst hi
      have hm1 : m % 2 = 0 := hm
      have hm2 : (m + 1) % 2 = 1 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm1, hm2]
    · obtain ⟨k', rfl⟩ : ∃ k', i = 1 + k' := ⟨i - 1, by omega⟩
      have h1 : Nat.testBit 1 (1 + k') = false := by
        rw [← Nat.testBit_shiftRight]
        simp
      have hshift : m >>> 1 = (m + 1) >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        omega
      rw [h1]
      simp only [Bool.false_xor]
      rw [← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight, hshift]
  have xor_odd : ∀ t : ℕ, Nat.xor 1 (2 * t + 1) = 2 * t := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ^^^ (2 * t + 1)) i = Nat.testBit (2 * t) i
    rw [Nat.testBit_xor]
    by_cases hi : i = 0
    · subst hi
      have hm1 : (2 * t) % 2 = 0 := by omega
      have hm2 : (2 * t + 1) % 2 = 1 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm1, hm2]
    · obtain ⟨k', rfl⟩ : ∃ k', i = 1 + k' := ⟨i - 1, by omega⟩
      have h1 : Nat.testBit 1 (1 + k') = false := by
        rw [← Nat.testBit_shiftRight]
        simp
      have hshift : (2 * t + 1) >>> 1 = (2 * t) >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        omega
      rw [h1]
      simp only [Bool.false_xor]
      rw [← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight, hshift]
  have e3 : (3 : ℚ) * (n : ℚ) = ((3 * n : ℕ) : ℚ) := by
    push_cast
    ring
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hx : Nat.xor 1 (7 * n) = 7 * n + 1 := xor_even _ (by omega)
    simp only [P5431432811932138398.a, A047392, A047392.P7919398381241261674.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hx, e3, hf (7 * n + 1), hf (3 * n)]
    have hdiv : (7 * n + 1) / 4 = n + (3 * n) / 4 := by omega
    rw [hdiv]
    push_cast
    ring
  · have hx : Nat.xor 1 (7 * n) = 2 * (7 * k + 3) := by
      have harg : 7 * n = 2 * (7 * k + 3) + 1 := by omega
      rw [harg]
      exact xor_odd _
    simp only [P5431432811932138398.a, A047392, A047392.P7919398381241261674.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hx, e3, hf (2 * (7 * k + 3)), hf (3 * n)]
    have hdiv : (2 * (7 * k + 3)) / 4 = n + (3 * n) / 4 := by omega
    rw [hdiv]
    push_cast
    ring
