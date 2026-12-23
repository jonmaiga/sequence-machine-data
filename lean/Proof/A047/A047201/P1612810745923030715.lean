import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[5*xor(1, n)]` -/
theorem A047201.P1612810745923030715.correct : A047201.P1612810745923030715.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P1612810745923030715.f1 j = 5 * Nat.xor 1 j := by
    intro j
    simp only [P1612810745923030715.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P1612810745923030715.f1 j ≠ x) ↔ x % 5 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h (Nat.xor 1 (x / 5))
      rw [hf1]
      have hxor : Nat.xor 1 (Nat.xor 1 (x / 5)) = x / 5 := by
        first
        | omega
        | (rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
        | (rw [Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
        | simp
        | simp [Nat.xor_assoc]
        | simp [← Nat.xor_assoc]
      rw [hxor]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P1612810745923030715.f1 j ≠ x) m = m - (m + 4) / 5 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 0
      · have hpm : ¬ ∀ j, P1612810745923030715.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P1612810745923030715.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P1612810745923030715.f1 j ≠ n + (n + 4) / 4 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P1612810745923030715.f1 j ≠ x)
      (n + (n + 4) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P1612810745923030715.f1 j ≠ x) n =
      n + (n + 4) / 4 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P1612810745923030715.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P1612810745923030715.a k =
      Nat.nth (fun x => ∀ j, P1612810745923030715.f1 j ≠ x) k := by
    intro k
    simp only [P1612810745923030715.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have key : ∀ k : ℕ, ((k + (k + 4) / 4 : ℕ) : ℤ) =
      (k : ℤ) + ⌊((k : ℚ) + 4) / 4⌋ := by
    intro k
    obtain ⟨q, r, hk, hr⟩ : ∃ q r, k = 4 * q + r ∧ r < 4 :=
      ⟨k / 4, k % 4, by omega, Nat.mod_lt _ (by norm_num)⟩
    have hdiv : (k + 4) / 4 = q + 1 := by omega
    have hrQ0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hrQ4 : (r : ℚ) < 4 := by exact_mod_cast hr
    have heq : ((k : ℚ) + 4) / 4 = (q : ℚ) + 1 + (r : ℚ) / 4 := by
      rw [hk]
      push_cast
      ring
    have hfloor : ⌊((k : ℚ) + 4) / 4⌋ = (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff, heq]
      push_cast
      constructor <;> linarith
    rw [hdiv, hfloor]
    push_cast
    ring
  have hA : A047201 (n + 1) =
      (n : ℤ) + ⌊((n : ℚ) + 4) / 4⌋ := rfl
  rw [ha_eq n, hnth, hA, key n]
