import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-4))²]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1` -/
theorem A047361.P16048388042424206971.correct : A047361.P16048388042424206971.Spec := by
  have hf : ∀ k : ℕ, P16048388042424206971.f1 k = if k = 0 then 0 else if k % 4 = 0 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 1, 1] (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := k) (by simpa using hk)
        interval_cases k <;> simpa [P16048388042424206971.f1] using h
      · have hlt : k - 4 < k := by omega
        have hle : 4 ≤ k := by omega
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 1, 1] (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := k) (by simpa using hle)
        have hstep : P16048388042424206971.f1 k = (2 - P16048388042424206971.f1 (k - 4)) ^ 2 := by
          simpa [P16048388042424206971.f1, hlt] using h
        rw [hstep, IH (k - 4) hlt]
        by_cases h0 : k - 4 = 0
        · have hk_eq : k = 4 := by omega
          subst hk_eq
          norm_num
        · have hk0 : k ≠ 0 := by omega
          by_cases hm : (k - 4) % 4 = 0
          · have hm' : k % 4 = 0 := by omega
            norm_num [hk0, hm', h0, hm]
          · have hm' : k % 4 ≠ 0 := by omega
            norm_num [hk0, hm', h0, hm]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P16048388042424206971.f1 j) = (n : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [Finset.sum_range_succ, hf]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih := IH m (by omega)
        have hfour : P16048388042424206971.f1 (m + 1) + P16048388042424206971.f1 (m + 2) + P16048388042424206971.f1 (m + 3) + P16048388042424206971.f1 (m + 4) = 7 := by
          have z1 : m + 1 ≠ 0 := by omega
          have z2 : m + 2 ≠ 0 := by omega
          have z3 : m + 3 ≠ 0 := by omega
          have z4 : m + 4 ≠ 0 := by omega
          have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
          rcases hm with hm | hm | hm | hm
          · have e1 : (m + 1) % 4 = 1 := by omega
            have e2 : (m + 2) % 4 = 2 := by omega
            have e3 : (m + 3) % 4 = 3 := by omega
            have e4 : (m + 4) % 4 = 0 := by omega
            norm_num [hf, z1, z2, z3, z4, e1, e2, e3, e4]
          · have e1 : (m + 1) % 4 = 2 := by omega
            have e2 : (m + 2) % 4 = 3 := by omega
            have e3 : (m + 3) % 4 = 0 := by omega
            have e4 : (m + 4) % 4 = 1 := by omega
            norm_num [hf, z1, z2, z3, z4, e1, e2, e3, e4]
          · have e1 : (m + 1) % 4 = 3 := by omega
            have e2 : (m + 2) % 4 = 0 := by omega
            have e3 : (m + 3) % 4 = 1 := by omega
            have e4 : (m + 4) % 4 = 2 := by omega
            norm_num [hf, z1, z2, z3, z4, e1, e2, e3, e4]
          · have e1 : (m + 1) % 4 = 0 := by omega
            have e2 : (m + 2) % 4 = 1 := by omega
            have e3 : (m + 3) % 4 = 2 := by omega
            have e4 : (m + 4) % 4 = 3 := by omega
            norm_num [hf, z1, z2, z3, z4, e1, e2, e3, e4]
        have hsumstep : (∑ j ∈ Finset.range (m + 4 + 1), P16048388042424206971.f1 j) = (∑ j ∈ Finset.range (m + 1), P16048388042424206971.f1 j) + 7 := by
          simp only [Finset.sum_range_succ]
          linear_combination hfour
        have hflooreq : ⌊(((m + 4 : ℕ) : ℚ) / 4)⌋ = ⌊(m : ℚ) / 4⌋ + 1 := by
          have hcast : (((m + 4 : ℕ) : ℚ) / 4) = (m : ℚ) / 4 + 1 := by
            push_cast
            ring
          rw [hcast, Int.floor_add_one]
        rw [hsumstep, ih, hflooreq]
        push_cast
        ring
  intro n
  have hrhs : ∀ n : ℕ, A047361 (n + 1) = (n : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    intro n
    simp only [A047361, A047361.P13751878751282116356.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  simp only [A047361.P16048388042424206971.a, SequenceMachineLib.memo_apply]
  rw [hsum n, hrhs n]
