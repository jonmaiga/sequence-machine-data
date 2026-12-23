import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(5, 4*n)-n]` -/
theorem A047246.P9122275099143795260.correct : A047246.P9122275099143795260.Spec := by
  classical
  have hlor8 : ∀ k : ℕ, Nat.lor 5 (8 * k) = 8 * k + 5 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 5 (8 * k) = 5 ||| (8 * k) from rfl, Nat.testBit_lor]
    rcases i with _ | _ | _ | i
    · have hm1 : (8 * k) % 2 = 0 := by omega
      have hm2 : (8 * k + 5) % 2 = 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hm1, hm2]
    · have hd1 : (8 * k) / 2 = 4 * k := by omega
      have hd2 : (8 * k + 5) / 2 = 4 * k + 2 := by omega
      have hm1 : (4 * k) % 2 = 0 := by omega
      have hm2 : (4 * k + 2) % 2 = 0 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hd1, hd2, hm1, hm2]
    · have hd1 : (8 * k) / 2 / 2 / 2 = k := by omega
      have hd2 : (8 * k + 5) / 2 / 2 / 2 = k := by omega
      have hm2 : (8 * k + 5) / 2 / 2 % 2 = 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hd1, hd2, hm2]
    · have hd1 : (8 * k) / 2 / 2 / 2 = k := by omega
      have hd2 : (8 * k + 5) / 2 / 2 / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hd1, hd2]
  have hlor84 : ∀ k : ℕ, Nat.lor 5 (8 * k + 4) = 8 * k + 5 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 5 (8 * k + 4) = 5 ||| (8 * k + 4) from rfl, Nat.testBit_lor]
    rcases i with _ | _ | _ | i
    · have hm1 : (8 * k + 4) % 2 = 0 := by omega
      have hm2 : (8 * k + 5) % 2 = 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hm1, hm2]
    · have hd1 : (8 * k + 4) / 2 = 4 * k + 2 := by omega
      have hd2 : (8 * k + 5) / 2 = 4 * k + 2 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hd1, hd2]
    · have hd1 : (8 * k + 4) / 2 / 2 / 2 = k := by omega
      have hd2 : (8 * k + 5) / 2 / 2 / 2 = k := by omega
      have hm2 : (8 * k + 5) / 2 / 2 % 2 = 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hd1, hd2, hm2]
    · have hd1 : (8 * k + 4) / 2 / 2 / 2 = k := by omega
      have hd2 : (8 * k + 5) / 2 / 2 / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, hd1, hd2]
  have hf_even : ∀ k : ℕ, P9122275099143795260.f1 (2 * k) = ((6 * k + 5 : ℕ) : ℤ) := by
    intro k
    have hlor_eq : Nat.lor 5 (4 * (2 * k)) = 8 * k + 5 := by
      rw [show 4 * (2 * k) = 8 * k by ring]
      exact hlor8 k
    simp only [P9122275099143795260.f1, SequenceMachineLib.memo_apply]
    rw [hlor_eq]
    push_cast
    ring
  have hf_odd : ∀ k : ℕ, P9122275099143795260.f1 (2 * k + 1) = ((6 * k + 4 : ℕ) : ℤ) := by
    intro k
    have hlor_eq : Nat.lor 5 (4 * (2 * k + 1)) = 8 * k + 5 := by
      rw [show 4 * (2 * k + 1) = 8 * k + 4 by ring]
      exact hlor84 k
    simp only [P9122275099143795260.f1, SequenceMachineLib.memo_apply]
    rw [hlor_eq]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ,
      (∀ j, P9122275099143795260.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 4 ∧ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [hf_odd]
        have hxeq : x = 6 * (x / 6) + 4 := by omega
        exact_mod_cast hxeq.symm
      · intro hx
        apply h (2 * (x / 6))
        rw [hf_even]
        have hxeq : x = 6 * (x / 6) + 5 := by omega
        exact_mod_cast hxeq.symm
    · intro hx j hEq
      obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · subst hk
        rw [hf_even] at hEq
        have hnat : 6 * k + 5 = x := by exact_mod_cast hEq
        exact hx.2 (by omega)
      · subst hk
        rw [hf_odd] at hEq
        have hnat : 6 * k + 4 = x := by exact_mod_cast hEq
        exact hx.1 (by omega)
  have ha_eq : ∀ k : ℕ, P9122275099143795260.a k =
      Nat.nth (fun x => ∀ j, P9122275099143795260.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P9122275099143795260.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P9122275099143795260.f1 j ≠ (x : ℤ)) m =
        4 * (m / 6) + min (m % 6) 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hbad : m % 6 = 4 ∨ m % 6 = 5
      · have hpm : ¬ ∀ j, P9122275099143795260.f1 j ≠ (m : ℤ) := by
          intro hp
          have hpc := (hp_iff m).mp hp
          rcases hbad with hb | hb
          · exact hpc.1 hb
          · exact hpc.2 hb
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P9122275099143795260.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hpm]
        omega
  have ha_rec : ∀ m : ℕ, A047246.P8842605921146798613.a m =
      SequenceMachineLib.rec [0, 1, 2, 3] (fun n a => a (n - 4) + 6) m := fun m => rfl
  have hrec : ∀ n : ℕ, A047246.P8842605921146798613.a n = n + 2 * (n / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> rw [ha_rec, SequenceMachineLib.rec_of_lt [0, 1, 2, 3]
          (fun n a => a (n - 4) + 6) (by decide)] <;> rfl
      · have hn4 : 4 ≤ n := by omega
        have hlt : n - 4 < n := by omega
        rw [ha_rec n, SequenceMachineLib.rec_of_le [0, 1, 2, 3]
          (fun n a => a (n - 4) + 6) hn4]
        show (if n - 4 < n then SequenceMachineLib.rec [0, 1, 2, 3]
          (fun n a => a (n - 4) + 6) (n - 4) else 0) + 6 = n + 2 * (n / 4)
        rw [if_pos hlt, ← ha_rec (n - 4), IH (n - 4) hlt]
        omega
  intro n
  have hbmod : (n + 2 * (n / 4)) % 6 ≠ 4 ∧ (n + 2 * (n / 4)) % 6 ≠ 5 := by omega
  have hp_b : ∀ j, P9122275099143795260.f1 j ≠ ((n + 2 * (n / 4) : ℕ) : ℤ) :=
    (hp_iff _).mpr hbmod
  have hcount_b : Nat.count (fun x => ∀ j, P9122275099143795260.f1 j ≠ (x : ℤ))
      (n + 2 * (n / 4)) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P9122275099143795260.f1 j ≠ (x : ℤ)) n =
      n + 2 * (n / 4) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P9122275099143795260.f1 j ≠ (x : ℤ)) hp_b
    rw [hcount_b] at h
    exact h
  have hA : A047246 (n + 1) =
      ((A047246.P8842605921146798613.a n : ℕ) : ℤ) := rfl
  rw [ha_eq n, hnth, hA, hrec n]
