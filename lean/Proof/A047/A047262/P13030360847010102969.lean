import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(or(1, n)+n)/3]` -/
theorem A047262.P13030360847010102969.correct : A047262.P13030360847010102969.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    show (1 ||| j).testBit i = (j + (1 - j % 2)).testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : Nat.testBit 1 0 = true := by decide
      have hodd : Nat.testBit (j + (1 - j % 2)) 0 = true := by
        have hmod : Nat.testBit (j + (1 - j % 2)) 0 = Nat.testBit ((j + (1 - j % 2)) % 2) 0 := by
          have h := Nat.testBit_mod_two_pow (j + (1 - j % 2)) 1 0
          simpa using h.symm
        have hmod2 : (j + (1 - j % 2)) % 2 = 1 := by omega
        rw [hmod, hmod2, h1]
      simp [h1, hodd]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h1 : Nat.testBit 1 (i' + 1) = false := by
        have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i' + 1) (by omega)
        simpa using hh
      have hd : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      simp only [h1, Bool.false_or]
      rw [Nat.testBit_succ, Nat.testBit_succ, hd]
  have hf : ∀ j : ℕ, P13030360847010102969.f1 j = ((2 * j + (1 - j % 2) : ℕ) : ℚ) / 3 := by
    intro j
    simp only [P13030360847010102969.f1, SequenceMachineLib.memo_apply, hlor j]
    push_cast
    ring
  have hpred_int : ∀ j : ℕ, (n : ℚ) < P13030360847010102969.f1 j ↔ 3 * n < 2 * j + (1 - j % 2) := by
    intro j
    rw [hf j]
    constructor
    · intro h
      have h2 : (3 : ℚ) * (n : ℚ) < (((2 * j + (1 - j % 2) : ℕ)) : ℚ) := by linarith
      exact_mod_cast h2
    · intro h
      have h2 : (((3 * n : ℕ)) : ℚ) < (((2 * j + (1 - j % 2) : ℕ)) : ℚ) := by exact_mod_cast h
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h2
      linarith
  have hb0 : P17301446676815896594.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 0 = 0
    simp [SequenceMachineLib.rec_of_lt]
  have hb1 : P17301446676815896594.a 1 = 2 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 1 = 2
    simp [SequenceMachineLib.rec_of_lt]
  have hb2 : P17301446676815896594.a 2 = 4 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 2 = 4
    simp [SequenceMachineLib.rec_of_lt]
  have hb3 : P17301446676815896594.a 3 = 5 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 3 = 5
    simp [SequenceMachineLib.rec_of_lt]
  have hb_all : ∀ m : ℕ, P17301446676815896594.a m = 6 * (m / 4) + (if m % 4 = 0 then 0 else if m % 4 = 1 then 2 else if m % 4 = 2 then 4 else 5) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have hrec : P17301446676815896594.a m = P17301446676815896594.a (m - 4) + 6 := by
          show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) m =
            SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (m - 4) + 6
          rw [SequenceMachineLib.rec_of_le _ _ hm4]
          simp [show m - 4 < m by omega]
        rw [hrec, ih (m - 4) (by omega)]
        have hmod : (m - 4) % 4 = m % 4 := by omega
        rw [hmod]
        omega
  set j0 := 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) with hj0
  have hb_n : P17301446676815896594.a n = j0 := by
    rw [hj0]
    exact hb_all n
  have hpred : ∀ j : ℕ, (n : ℚ) < P13030360847010102969.f1 j ↔ j0 ≤ j := by
    intro j
    rw [hpred_int j, hj0]
    have hr_cases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have h := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hr_cases with hr | hr | hr | hr <;> simp [hr] <;> omega
  have hnth : Nat.nth (fun j => (n : ℚ) < P13030360847010102969.f1 j) 0 = j0 := by
    have hpred_eq : (fun j => (n : ℚ) < P13030360847010102969.f1 j) = (fun j => j0 ≤ j) := by
      funext j
      exact propext (hpred j)
    rw [hpred_eq]
    have hcount : Nat.count (fun j => j0 ≤ j) j0 = 0 := by
      solve
        | simp [Nat.count_eq_zero]
        | simp only [Nat.count_eq_zero] <;> intro j hj <;> omega
        | unfold Nat.count <;> simp [Finset.filter_eq_empty_iff]
        | simp [Nat.count]
    have hinf : Set.Infinite {j | j0 ≤ j} := by
      solve
        | simp
        | exact Set.infinite_Ici
        | apply Set.infinite_of_forall_exists_gt <;> intro a <;> exact ⟨a + j0 + 1, (by simp only [Set.mem_setOf_eq]; omega), (by omega)⟩
    solve
      | exact Nat.nth_ge _ _
      | exact Nat.nth_le _ _
      | simp
      | simp [Nat.nth_ge]
      | rw [← hcount] <;> exact Nat.nth_count (by simp)
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite hinf (by simp)
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite (by simp) hinf
      | rw [← hcount] <;> exact Nat.nth_count hinf (by simp)
      | rw [← hcount] <;> exact Nat.nth_count (by simp) hinf
      | rw [← hcount] <;> simp [Nat.nth_count]
      | rw [← hcount] <;> simp [Nat.nth_count_of_infinite, hinf]
  have ha_nat : P13030360847010102969.a n = j0 := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P13030360847010102969.f1 j) 0 = j0
    rw [SequenceMachineLib.nth_eq, hnth]
  rw [ha_nat]
  simp only [A047262, Nat.add_sub_cancel]
  rw [hb_n]
