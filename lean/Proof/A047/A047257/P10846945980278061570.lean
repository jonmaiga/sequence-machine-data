import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(5, n)]-(n+1)` -/
theorem A047257.P10846945980278061570.correct : A047257.P10846945980278061570.Spec := by
  intro n
  have hf_formula : ∀ j : ℕ, P10846945980278061570.f1 j =
      8 * (j / 8) + 2 * ((j / 2) % 2) + 5 := by
    intro j
    simp only [P10846945980278061570.f1, SequenceMachineLib.memo_apply]
    apply Nat.eq_of_testBit_eq
    intro i
    change ((5 : ℕ) ||| j).testBit i = (8 * (j / 8) + 2 * ((j / 2) % 2) + 5).testBit i
    rw [Nat.testBit_lor]
    by_cases hi : i < 3
    · interval_cases i
      · have h5 : Nat.testBit 5 0 = true := by decide
        have hmod : (8 * (j / 8) + 2 * ((j / 2) % 2) + 5) % 2 = 1 := by omega
        rw [h5]
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
      · have h5 : Nat.testBit 5 1 = false := by decide
        have hmod : ((8 * (j / 8) + 2 * ((j / 2) % 2) + 5) / 2) % 2 = (j / 2) % 2 := by omega
        rw [h5]
        simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hmod]
      · have h5 : Nat.testBit 5 2 = true := by decide
        have hmod : (((8 * (j / 8) + 2 * ((j / 2) % 2) + 5) / 2) / 2) % 2 = 1 := by omega
        rw [h5]
        simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hmod]
    · have hi3 : 3 ≤ i := by omega
      obtain ⟨k, hk⟩ : ∃ k, i = Nat.succ (Nat.succ (Nat.succ k)) :=
        ⟨i - 3, by omega⟩
      rw [hk]
      have hdiv : (8 * (j / 8) + 2 * ((j / 2) % 2) + 5) / 2 / 2 / 2 = j / 2 / 2 / 2 := by omega
      have hdiv5 : 5 / 2 / 2 / 2 = 0 := by norm_num
      simp [Nat.testBit_succ, hdiv, hdiv5]
  have hpred : ∀ j : ℕ, (∀ l < j, P10846945980278061570.f1 l < P10846945980278061570.f1 j) ↔ j % 8 = 0 ∨ j % 8 = 2 := by
    intro j
    constructor
    · intro h
      by_cases hj : j % 8 = 0 ∨ j % 8 = 2
      · exact hj
      · exfalso
        have hlt := h (8 * (j / 8) + 2 * ((j / 2) % 2)) (by omega)
        rw [hf_formula (8 * (j / 8) + 2 * ((j / 2) % 2)), hf_formula j] at hlt
        have hdiv8 : (8 * (j / 8) + 2 * ((j / 2) % 2)) / 8 = j / 8 := by omega
        have hbit1 : ((8 * (j / 8) + 2 * ((j / 2) % 2)) / 2) % 2 = (j / 2) % 2 := by omega
        omega
    · intro hj l hl
      rw [hf_formula l, hf_formula j]
      omega
  have hcount_formula : ∀ m : ℕ, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) m =
      2 * (m / 8) + min 2 ((m % 8 + 1) / 2) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases hm : m % 8 = 0 ∨ m % 8 = 2
        · simp [hm]
          omega
        · simp [hm]
          omega
  set m0 := 8 * (n / 2) + (n % 2) * 2 with hm0def
  have hm0_pred : m0 % 8 = 0 ∨ m0 % 8 = 2 := by omega
  have hcount_m0 : Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) m0 = n := by
    rw [hcount_formula]
    omega
  have hnth_simple : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) n = m0 := by
    have h := Nat.nth_count (p := fun j => j % 8 = 0 ∨ j % 8 = 2) hm0_pred
    rw [hcount_m0] at h
    exact h
  have hnth_val : SequenceMachineLib.nth (fun j => ∀ l < j, P10846945980278061570.f1 l < P10846945980278061570.f1 j) n = m0 := by
    have hfun : (fun j => ∀ l < j, P10846945980278061570.f1 l < P10846945980278061570.f1 j) = (fun j => j % 8 = 0 ∨ j % 8 = 2) := by
      funext j
      exact propext (hpred j)
    simp only [SequenceMachineLib.nth_eq, hfun]
    exact hnth_simple
  have hfm0 : P10846945980278061570.f1 m0 = 8 * (n / 2) + 2 * (n % 2) + 5 := by
    rw [hf_formula m0]
    omega
  have hsub : n + 1 - 1 = n := by omega
  simp only [P10846945980278061570.a, SequenceMachineLib.memo_apply]
  rw [hnth_val, hfm0]
  simp only [A047257, P17360872395196729872.a, SequenceMachineLib.memo_apply, hsub]
  push_cast
  by_cases hn : n % 2 = 0
  · have hpow : (-1 : ℤ) ^ (n + 1) = -1 := by
      have h1 : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [h1, pow_add, pow_mul]
      simp
    rw [hpow]
    omega
  · have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
      have h1 : n + 1 = 2 * (n / 2 + 1) := by omega
      rw [h1, pow_mul]
      simp
    rw [hpow]
    omega
