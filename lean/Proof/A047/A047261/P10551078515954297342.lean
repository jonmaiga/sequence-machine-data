import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²]+(n+1)²%3` -/
theorem A047261.P10551078515954297342.correct : A047261.P10551078515954297342.Spec := by
  intro n
  have key : ∀ k : ℕ, A047261.P2974273248751901373.a k = (2 * (k : ℤ) + 1) + (((k + 1) ^ 2 % 3 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [A047261.P2974273248751901373.a, SequenceMachineLib.rec_of_lt]
    · have hk4 : 4 ≤ k := by omega
      have hrec : A047261.P2974273248751901373.a k = A047261.P2974273248751901373.a (k - 1) + A047261.P2974273248751901373.a (k - 3) - A047261.P2974273248751901373.a (k - 4) := by
        have h0 := SequenceMachineLib.rec_of_le ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by norm_num; omega)
        simp only [A047261.P2974273248751901373.a]
        rw [h0]
        simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
      have ih1 := ih (k - 1) (by omega)
      have ih3 := ih (k - 3) (by omega)
      have ih4 := ih (k - 4) (by omega)
      rw [hrec, ih1, ih3, ih4]
      have e1 : k - 1 + 1 = k := by omega
      have e3 : k - 3 + 1 = k - 2 := by omega
      have e4 : k - 4 + 1 = k - 3 := by omega
      have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have c3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
      have c4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
      rw [e1, e3, e4, c1, c3, c4]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
        have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
        omega
      rcases hmod with h | h | h
      · have h1 : (k + 1) % 3 = 1 := by omega
        have h2 : (k - 2) % 3 = 1 := by omega
        have h3 : (k - 3) % 3 = 0 := by omega
        have r1 : (k + 1) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
        have r2 : k ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h]
        have r3 : (k - 2) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
        have r4 : (k - 3) ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h3]
        rw [r1, r2, r3, r4]
        push_cast
        ring
      · have h1 : (k + 1) % 3 = 2 := by omega
        have h2 : (k - 2) % 3 = 2 := by omega
        have h3 : (k - 3) % 3 = 1 := by omega
        have r1 : (k + 1) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
        have r2 : k ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
        have r3 : (k - 2) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
        have r4 : (k - 3) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h3]
        rw [r1, r2, r3, r4]
        push_cast
        ring
      · have h1 : (k + 1) % 3 = 0 := by omega
        have h2 : (k - 2) % 3 = 0 := by omega
        have h3 : (k - 3) % 3 = 2 := by omega
        have r1 : (k + 1) ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h1]
        have r2 : k ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
        have r3 : (k - 2) ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h2]
        have r4 : (k - 3) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h3]
        rw [r1, r2, r3, r4]
        push_cast
        ring
  have ha : P10551078515954297342.a n = (2 * (n : ℤ) + 1) + (((n + 1) ^ 2 % 3 : ℕ) : ℤ) := by
    simp only [P10551078515954297342.a, P10551078515954297342.f1, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hrhs : A047261 (n + 1) = A047261.P2974273248751901373.a n := by
    simp [A047261]
  rw [ha, hrhs, key n]
