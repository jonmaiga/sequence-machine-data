import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(3, 2*n)]+n` -/
theorem A047269.P7518348474994655555.correct : A047269.P7518348474994655555.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 3 (2 * j) = 2 * j + (3 - 2 * (j % 2)) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    show (3 ||| 2 * j).testBit i = (2 * j + (3 - 2 * (j % 2))).testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : Nat.testBit 3 0 = true := by decide
      have hodd : Nat.testBit (2 * j + (3 - 2 * (j % 2))) 0 = true := by
        have hmod : Nat.testBit (2 * j + (3 - 2 * (j % 2))) 0 =
            Nat.testBit ((2 * j + (3 - 2 * (j % 2))) % 2) 0 := by
          have h := Nat.testBit_mod_two_pow (2 * j + (3 - 2 * (j % 2))) 1 0
          simpa using h.symm
        have hmod2 : (2 * j + (3 - 2 * (j % 2))) % 2 = 1 := by omega
        rw [hmod, hmod2]
        decide
      simp [h1, hodd]
    · by_cases hi1 : i = 1
      · subst hi1
        have h1 : Nat.testBit 3 1 = true := by decide
        have hodd : Nat.testBit (2 * j + (3 - 2 * (j % 2))) 1 = true := by
          have hmod : Nat.testBit (2 * j + (3 - 2 * (j % 2))) 1 =
              Nat.testBit ((2 * j + (3 - 2 * (j % 2))) % 4) 1 := by
            have h := Nat.testBit_mod_two_pow (2 * j + (3 - 2 * (j % 2))) 2 1
            simpa using h.symm
          have hmod4 : (2 * j + (3 - 2 * (j % 2))) % 4 = 3 := by omega
          rw [hmod, hmod4]
          decide
        simp [h1, hodd]
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
        have h3false : Nat.testBit 3 (i'' + 1 + 1) = false := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          show Nat.testBit 0 i'' = false
          simp
        have hd : (2 * j + (3 - 2 * (j % 2))) / 2 / 2 = (2 * j) / 2 / 2 := by omega
        simp only [h3false, Bool.false_or]
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hd]
  have hf1 : ∀ j : ℕ, A047269.P7518348474994655555.f1 j = 2 * j + (3 - 2 * (j % 2)) := by
    intro j
    show Nat.lor 3 (2 * j) = 2 * j + (3 - 2 * (j % 2))
    exact hlor j
  have hpred : ∀ j : ℕ, (n < A047269.P7518348474994655555.f1 j) ↔ 2 * ((n + 1) / 4) ≤ j := by
    intro j
    rw [hf1 j]
    omega
  have hnth : Nat.nth (fun j => n < A047269.P7518348474994655555.f1 j) 0 = 2 * ((n + 1) / 4) := by
    have hpred_eq : (fun j => n < A047269.P7518348474994655555.f1 j) =
        (fun j => 2 * ((n + 1) / 4) ≤ j) := by
      funext j
      exact propext (hpred j)
    rw [hpred_eq]
    have hcount : Nat.count (fun j => 2 * ((n + 1) / 4) ≤ j) (2 * ((n + 1) / 4)) = 0 := by
      solve
        | simp [Nat.count_eq_zero]
        | simp only [Nat.count_eq_zero] <;> intro j hj <;> omega
        | unfold Nat.count <;> simp [Finset.filter_eq_empty_iff]
        | simp [Nat.count]
    have hinf : Set.Infinite {j | 2 * ((n + 1) / 4) ≤ j} := by
      solve
        | simp
        | exact Set.infinite_Ici
        | apply Set.infinite_of_forall_exists_gt <;> intro a <;> exact ⟨a + (2 * ((n + 1) / 4)) + 1, (by simp only [Set.mem_setOf_eq]; omega), (by omega)⟩
    solve
      | exact Nat.nth_ge _ _
      | exact Nat.nth_le _ _
      | simp
      | simp [Nat.nth_ge]
      | rw [← hcount] <;> exact Nat.nth_count (by simp)
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite hinf (by simp)
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite (by simp) hinf
      | rw [← hcount] <;> exact Nat.nth_count hinf (by simp)
      | rw [← hcount] <;> simp [Nat.nth_count]
      | rw [← hcount] <;> simp [Nat.nth_count_of_infinite, hinf]
  have ha_nat : A047269.P7518348474994655555.a n = 2 * ((n + 1) / 4) + n := by
    show SequenceMachineLib.nth (fun j => n < A047269.P7518348474994655555.f1 j) 0 + n =
      2 * ((n + 1) / 4) + n
    rw [SequenceMachineLib.nth_eq, hnth]
  have hfloor : ⌊((n : ℚ) + 1) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have h_low_nat : ((n + 1) / 4) * 4 ≤ n + 1 := by omega
      have h_low : (((n + 1) / 4 : ℕ) : ℚ) * 4 ≤ (n : ℚ) + 1 := by exact_mod_cast h_low_nat
      linarith
    · have h_high_nat : n + 1 < (((n + 1) / 4) + 1) * 4 := by omega
      have h_high : (n : ℚ) + 1 < ((((n + 1) / 4 : ℕ) : ℚ) + 1) * 4 := by exact_mod_cast h_high_nat
      linarith
  rw [ha_nat]
  simp only [A047269, A047269.P17480727104788875.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  ring
