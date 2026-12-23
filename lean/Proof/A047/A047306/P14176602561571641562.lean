import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A017077(n)-n]` -/
theorem A047306.P14176602561571641562.correct : A047306.P14176602561571641562.Spec := by
  classical
  have hf : ∀ j : ℕ, A047306.P14176602561571641562.f1 j = 7 * (j : ℤ) + 1 := by
    intro j
    simp only [A047306.P14176602561571641562.f1, SequenceMachineLib.memo_apply, A017077, A017077.P465032159772507632.a]
    push_cast
    ring
  have hpEquiv : ∀ x : ℕ, (∀ j, A047306.P14176602561571641562.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      have hfx := h (x / 7)
      rw [hf (x / 7)] at hfx
      apply hfx
      have hxeq : x = 7 * (x / 7) + 1 := by omega
      exact_mod_cast hxeq.symm
    · intro h j hj
      rw [hf j] at hj
      have hxeq : x = 7 * j + 1 := by
        have h2 : (x : ℤ) = 7 * (j : ℤ) + 1 := hj.symm
        exact_mod_cast h2
      apply h
      omega
  have hb_p : ∀ n : ℕ, ∀ j, A047306.P14176602561571641562.f1 j ≠ ((n + (n + 5) / 6 : ℕ) : ℤ) := by
    intro n
    exact (hpEquiv _).mpr (by omega)
  have hb_count : ∀ n : ℕ, Nat.count (fun x : ℕ => ∀ j, A047306.P14176602561571641562.f1 j ≠ (x : ℤ)) (n + (n + 5) / 6) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        by_cases hgap : n + (n + 5) / 6 + 1 = n + 1 + (n + 1 + 5) / 6
        · have heq : n + 1 + (n + 1 + 5) / 6 = (n + (n + 5) / 6) + 1 := hgap.symm
          rw [heq, Nat.count_succ, ih, if_pos (hb_p n)]
        · have hgap2 : n + 1 + (n + 1 + 5) / 6 = (n + (n + 5) / 6) + 2 := by omega
          have hmid : ¬ ∀ j, A047306.P14176602561571641562.f1 j ≠ (((n + (n + 5) / 6) + 1 : ℕ) : ℤ) := by
            intro hm
            have hm2 := (hpEquiv _).mp hm
            omega
          rw [hgap2]
          have h2eq : (n + (n + 5) / 6) + 2 = ((n + (n + 5) / 6) + 1) + 1 := by omega
          rw [h2eq, Nat.count_succ, Nat.count_succ, ih, if_neg hmid, if_pos (hb_p n)]
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j, A047306.P14176602561571641562.f1 j ≠ (x : ℤ)) n = n + (n + 5) / 6 := by
    intro n
    have key : Nat.nth (fun x : ℕ => ∀ j, A047306.P14176602561571641562.f1 j ≠ (x : ℤ)) (Nat.count (fun x : ℕ => ∀ j, A047306.P14176602561571641562.f1 j ≠ (x : ℤ)) (n + (n + 5) / 6)) = n + (n + 5) / 6 := Nat.nth_count (hb_p n)
    rw [hb_count n] at key
    exact key
  have hfloorNat : ∀ m : ℕ, ⌊(m : ℚ) / 6⌋ = ((m / 6 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have h1 : 6 * (m / 6) ≤ m := by omega
      have h1q : (6 : ℚ) * ((m / 6 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
      linarith
    · have h2 : m < 6 * ((m / 6) + 1) := by omega
      have h2q : (m : ℚ) < (6 : ℚ) * (((m / 6 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
      linarith
  have hfl : ∀ n : ℕ, ⌊((n : ℤ) - 1 : ℚ) / 6⌋ = (((n + 5) / 6 : ℕ) : ℤ) - 1 := by
    intro n
    cases n with
    | zero =>
        push_cast
        rw [Int.floor_eq_iff]
        norm_num
    | succ m =>
        push_cast
        simp only [add_sub_cancel_right]
        rw [hfloorNat m]
        omega
  have hb_eq_int : ∀ n : ℕ, ((n + (n + 5) / 6 : ℕ) : ℤ) = A047306 (n + 1) := by
    intro n
    simp only [A047306, A047306.P11163622498851156011.a, SequenceMachineLib.memo_apply, Nat.succ_sub_one]
    rw [hfl n]
    omega
  intro n
  have ha : A047306.P14176602561571641562.a n = n + (n + 5) / 6 := by
    simp only [A047306.P14176602561571641562.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  rw [ha]
  exact hb_eq_int n
