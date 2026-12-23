import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3*xor(1, 2*n)]` -/
theorem A047263.P11688573592087583257.correct : A047263.P11688573592087583257.Spec := by
  classical
  intro n
  have hx : ∀ t : ℕ, Nat.xor 1 (2 * t) = 2 * t + 1 := by
    intro t
    show (1 : ℕ) ^^^ (2 * t) = 2 * t + 1
    apply Nat.eq_of_testBit_eq
    intro i
    have ht1 : ∀ k, Nat.testBit 1 (Nat.succ k) = false := by
      intro k
      simp [Nat.testBit_succ]
    have ht2 : ∀ k, Nat.testBit (2 * t) (Nat.succ k) = Nat.testBit t k := by
      intro k
      rw [Nat.testBit_succ, show (2 * t) / 2 = t by omega]
    have ht3 : ∀ k, Nat.testBit (2 * t + 1) (Nat.succ k) = Nat.testBit t k := by
      intro k
      rw [Nat.testBit_succ, show (2 * t + 1) / 2 = t by omega]
    cases i with
    | zero =>
      have hm0 : (2 * t) % 2 = 0 := by omega
      have hm1 : (2 * t + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.bodd, hm0, hm1]
    | succ k =>
      rw [Nat.testBit_xor, ht1 k, ht2 k, ht3 k]
      simp
  have hf : ∀ j, P11688573592087583257.f1 j = 6 * j + 3 := by
    intro j
    simp only [P11688573592087583257.f1, SequenceMachineLib.memo_apply]
    rw [hx j]
    ring
  have hiff : ∀ x : ℕ, (∀ j, P11688573592087583257.f1 j ≠ x) ↔ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro hxcontra hmod
      apply hxcontra (x / 6)
      rw [hf (x / 6)]
      omega
    · intro hxmod j hj
      rw [hf j] at hj
      exact hxmod (by omega)
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P11688573592087583257.f1 j ≠ x) m = m - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 3
      · have hp : ¬ (∀ j, P11688573592087583257.f1 j ≠ m) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P11688573592087583257.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P11688573592087583257.f1 j ≠ (n + (n + 2) / 5) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P11688573592087583257.f1 j ≠ x) (n + (n + 2) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P11688573592087583257.f1 j ≠ x) n = n + (n + 2) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11688573592087583257.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P11688573592087583257.a n = n + (n + 2) / 5 := by
    simp only [P11688573592087583257.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have h1 : ((n + 2) / 5) * 5 ≤ n + 2 := by omega
  have h2 : n + 2 < (((n + 2) / 5) + 1) * 5 := by omega
  have h1q : (((n + 2) / 5 : ℕ) : ℚ) * 5 ≤ (n : ℚ) + 2 := by
    have h1' : ((((n + 2) / 5) * 5 : ℕ) : ℚ) ≤ (((n + 2 : ℕ)) : ℚ) := by exact_mod_cast h1
    push_cast at h1'
    exact h1'
  have h2q : (n : ℚ) + 2 < ((((n + 2) / 5 : ℕ) : ℚ) + 1) * 5 := by
    have h2' : (((n + 2 : ℕ)) : ℚ) < (((((n + 2) / 5) + 1) * 5 : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h2'
    exact h2'
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 5⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
      linarith [h1q]
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
      linarith [h2q]
  have hRHS : A047263 (n + 1) = ((n + (n + 2) / 5 : ℕ) : ℤ) := by
    simp only [A047263, A047263.P10177617567604490545.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor]
    push_cast
    ring
  rw [ha, hRHS]
