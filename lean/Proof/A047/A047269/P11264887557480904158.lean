import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[xor(1, 2+3*n)]` -/
theorem A047269.P11264887557480904158.correct : A047269.P11264887557480904158.Spec := by
  classical
    intro n
    have hf : ∀ j, P11264887557480904158.f1 j = Nat.xor 1 (2 + 3 * j) := by
      intro j
      simp [P11264887557480904158.f1]
    have hxor : ∀ t : ℕ, Nat.xor 1 (Nat.xor 1 t) = t := by
      intro t
      have he : ∀ a b : ℕ, Nat.xor a b = (a ^^^ b) := fun a b => rfl
      rw [he 1 (Nat.xor 1 t), he 1 t, ← Nat.xor_assoc]
      simp
    have hdiv : ∀ a b : ℕ, (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      intro a b
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [← Nat.testBit_succ, Nat.testBit_xor]
    have hflip_even : ∀ m, Nat.xor 1 (2 * m) = 2 * m + 1 := by
      intro m
      show (1 ^^^ (2 * m)) = 2 * m + 1
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp
      | succ i =>
        have e1 : (2 * m + 1) / 2 = m := by omega
        have e2 : (2 * m) / 2 = m := by omega
        simp only [Nat.testBit_succ]
        rw [hdiv, e1, e2]
        simp
    have hflip_odd : ∀ m, Nat.xor 1 (2 * m + 1) = 2 * m := by
      intro m
      have h : Nat.xor 1 (Nat.xor 1 (2 * m)) = Nat.xor 1 (2 * m + 1) := by
        rw [hflip_even m]
      rw [hxor (2 * m)] at h
      exact h.symm
    have hiff : ∀ x : ℕ, (∀ j, P11264887557480904158.f1 j ≠ x) ↔ x % 6 ≠ 3 ∧ x % 6 ≠ 4 := by
      intro x
      constructor
      · intro hx
        constructor
        · intro hmod
          apply hx (2 * (x / 6))
          rw [hf (2 * (x / 6))]
          have e : 2 + 3 * (2 * (x / 6)) = 2 * (3 * (x / 6) + 1) := by ring
          rw [e, hflip_even]
          omega
        · intro hmod
          apply hx (2 * (x / 6) + 1)
          rw [hf (2 * (x / 6) + 1)]
          have e : 2 + 3 * (2 * (x / 6) + 1) = 2 * (3 * (x / 6) + 2) + 1 := by ring
          rw [e, hflip_odd]
          omega
      · intro hx j hj
        rw [hf j] at hj
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · have e : 2 + 3 * j = 2 * (3 * k + 1) := by omega
          rw [e, hflip_even] at hj
          exact hx.1 (by omega)
        · have e : 2 + 3 * j = 2 * (3 * k + 2) + 1 := by omega
          rw [e, hflip_odd] at hj
          exact hx.2 (by omega)
    have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P11264887557480904158.f1 j ≠ x) m = 4 * (m / 6) + min (m % 6) 3 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases h3 : m % 6 = 3
        · have hp : ¬ (∀ j, P11264887557480904158.f1 j ≠ m) := fun h => ((hiff m).mp h).1 h3
          rw [if_neg hp]
          omega
        · by_cases h4 : m % 6 = 4
          · have hp : ¬ (∀ j, P11264887557480904158.f1 j ≠ m) := fun h => ((hiff m).mp h).2 h4
            rw [if_neg hp]
            omega
          · have hp : ∀ j, P11264887557480904158.f1 j ≠ m := (hiff m).mpr ⟨h3, h4⟩
            rw [if_pos hp]
            omega
    have hp_g : ∀ j, P11264887557480904158.f1 j ≠ (n + 2 * ((n + 1) / 4)) := (hiff _).mpr (by omega)
    have hcount_g : Nat.count (fun x : ℕ => ∀ j, P11264887557480904158.f1 j ≠ x) (n + 2 * ((n + 1) / 4)) = n := by
      rw [hcount]
      omega
    have hnth : Nat.nth (fun x : ℕ => ∀ j, P11264887557480904158.f1 j ≠ x) n = n + 2 * ((n + 1) / 4) := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11264887557480904158.f1 j ≠ x) hp_g
      rw [hcount_g] at h
      exact h
    have ha : P11264887557480904158.a n = n + 2 * ((n + 1) / 4) := by
      simp only [P11264887557480904158.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth
    have hfloor : ⌊((n : ℚ) + 1) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have h1 : ((n + 1) / 4) * 4 ≤ n + 1 := by omega
      have h2 : n + 1 < (((n + 1) / 4) + 1) * 4 := by omega
      constructor
      · rw [le_div_iff₀ (show (0 : ℚ) < 4 by norm_num)]
        exact_mod_cast h1
      · rw [div_lt_iff₀ (show (0 : ℚ) < 4 by norm_num)]
        exact_mod_cast h2
    have hA : A047269 (n + 1) = (n : ℤ) + 2 * ⌊((n : ℚ) + 1) / 4⌋ := by
      simp [A047269, A047269.P17480727104788875.a]
    have hRHS : A047269 (n + 1) = ((n + 2 * ((n + 1) / 4) : ℕ) : ℤ) := by
      rw [hA, hfloor]
      push_cast
      ring
    rw [ha, hRHS]
