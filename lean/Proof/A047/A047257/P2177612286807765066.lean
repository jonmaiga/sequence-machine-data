import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[or(1, (n+1)²)]+n` -/
theorem A047257.P2177612286807765066.correct : A047257.P2177612286807765066.Spec := by
  unfold A047257.P2177612286807765066.Spec
  intro n
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ k, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hlor_odd : ∀ k, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have m1 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit_zero, m1]
    | succ i =>
      have d1 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, hdiv_lor]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    subst hk
    have h1 : Nat.lor 1 ((k + k + 1) ^ 2) = (k + k + 1) ^ 2 := by
      have e : (k + k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
      rw [e, hlor_odd]
    have h2 : Nat.lor 1 ((k + k + 1 + 1) ^ 2) = (k + k + 1 + 1) ^ 2 + 1 := by
      have e : (k + k + 1 + 1) ^ 2 = 2 * (2 * k * k + 4 * k + 2) := by ring
      rw [e, hlor_even]
    have hp : (-1 : ℤ) ^ (k + k + 1) = -1 := by
      have e : k + k + 1 = 2 * k + 1 := by ring
      rw [e, pow_add, pow_mul]
      simp
    simp only [A047257.P2177612286807765066.a, A047257.P2177612286807765066.f1,
      A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [h1, h2, hp]
    push_cast
    ring
  · obtain ⟨k, hk⟩ := hn
    subst hk
    have h1 : Nat.lor 1 ((2 * k + 1 + 1) ^ 2) = (2 * k + 1 + 1) ^ 2 + 1 := by
      have e : (2 * k + 1 + 1) ^ 2 = 2 * (2 * k * k + 4 * k + 2) := by ring
      rw [e, hlor_even]
    have h2 : Nat.lor 1 ((2 * k + 1 + 1 + 1) ^ 2) = (2 * k + 1 + 1 + 1) ^ 2 := by
      have e : (2 * k + 1 + 1 + 1) ^ 2 = 2 * (2 * k * k + 6 * k + 4) + 1 := by ring
      rw [e, hlor_odd]
    have hp : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e, pow_mul]
      simp
    simp only [A047257.P2177612286807765066.a, A047257.P2177612286807765066.f1,
      A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [h1, h2, hp]
    push_cast
    ring
