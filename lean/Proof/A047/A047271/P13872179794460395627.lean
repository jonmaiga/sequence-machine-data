import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[floor((1/6-n)²)]` -/
theorem A047271.P13872179794460395627.correct : A047271.P13872179794460395627.Spec := by
  intro n
  have hf0 : ∀ k : ℕ, P13872179794460395627.f1 (3 * k)
      = 9 * (k : ℤ) ^ 2 - (k : ℤ) := by
    intro k
    simp only [P13872179794460395627.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    have heq : ((1 : ℚ) / 6 - (((3 * k : ℕ) : ℚ))) ^ 2
        = (9 * (k : ℚ) ^ 2 - (k : ℚ)) + 1 / 36 := by
      push_cast
      ring
    rw [heq]
    constructor <;> push_cast <;> linarith
  have hf1 : ∀ k : ℕ, P13872179794460395627.f1 (3 * k + 1)
      = 9 * (k : ℤ) ^ 2 + 5 * (k : ℤ) := by
    intro k
    simp only [P13872179794460395627.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    have heq : ((1 : ℚ) / 6 - (((3 * k + 1 : ℕ) : ℚ))) ^ 2
        = (9 * (k : ℚ) ^ 2 + 5 * (k : ℚ)) + 25 / 36 := by
      push_cast
      ring
    rw [heq]
    constructor <;> push_cast <;> linarith
  have hf2 : ∀ k : ℕ, P13872179794460395627.f1 (3 * k + 2)
      = 9 * (k : ℤ) ^ 2 + 11 * (k : ℤ) + 3 := by
    intro k
    simp only [P13872179794460395627.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    have heq : ((1 : ℚ) / 6 - (((3 * k + 2 : ℕ) : ℚ))) ^ 2
        = (9 * (k : ℚ) ^ 2 + 11 * (k : ℚ) + 3) + 13 / 36 := by
      push_cast
      ring
    rw [heq]
    constructor <;> push_cast <;> linarith
  have ha_formula : ∀ m : ℕ, P13872179794460395627.a m
      = if m % 3 = 0 then 2 * (m : ℤ) else 2 * (m : ℤ) + 1 := by
    intro m
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 3 * k := ⟨m / 3, by omega⟩
      simp only [P13872179794460395627.a, SequenceMachineLib.memo_apply]
      rw [hf1 k, hf0 k, if_pos (show (3 * k) % 3 = 0 by omega)]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      simp only [P13872179794460395627.a, SequenceMachineLib.memo_apply]
      have e : 3 * k + 1 + 1 = 3 * k + 2 := by ring
      rw [e, hf2 k, hf1 k, if_neg (show ¬ (3 * k + 1) % 3 = 0 by omega)]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 3 * k + 2 := ⟨m / 3, by omega⟩
      simp only [P13872179794460395627.a, SequenceMachineLib.memo_apply]
      have e : 3 * k + 2 + 1 = 3 * (k + 1) := by ring
      rw [e, hf0 (k + 1), hf2 k, if_neg (show ¬ (3 * k + 2) % 3 = 0 by omega)]
      push_cast
      ring
  have hb0 : P4758711387469422698.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 3, 5, 6] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simp only [P4758711387469422698.a]
    rw [h]
    simp
  have hb1 : P4758711387469422698.a 1 = 3 := by
    have hlt : (1 : ℕ) < ([0, 3, 5, 6] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simp only [P4758711387469422698.a]
    rw [h]
    simp
  have hb2 : P4758711387469422698.a 2 = 5 := by
    have hlt : (2 : ℕ) < ([0, 3, 5, 6] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simp only [P4758711387469422698.a]
    rw [h]
    simp
  have hb3 : P4758711387469422698.a 3 = 6 := by
    have hlt : (3 : ℕ) < ([0, 3, 5, 6] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simp only [P4758711387469422698.a]
    rw [h]
    simp
  have hb_formula : ∀ m : ℕ, P4758711387469422698.a m
      = if m % 3 = 0 then 2 * (m : ℤ) else 2 * (m : ℤ) + 1 := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m < 4
    · interval_cases m <;> simp only [hb0, hb1, hb2, hb3] <;> norm_num
    · have hm4 : 4 ≤ m := by omega
      have hstep : P4758711387469422698.a m
          = P4758711387469422698.a (m - 1) + P4758711387469422698.a (m - 3)
            - P4758711387469422698.a (m - 4) := by
        have hle : ([0, 3, 5, 6] : List ℤ).length ≤ m := by
          simpa using hm4
        have h := SequenceMachineLib.rec_of_le ([0, 3, 5, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
        simp only [P4758711387469422698.a]
        rw [h]
        dsimp only
        rw [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega),
          if_pos (show m - 4 < m by omega)]
      rw [hstep, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
      have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega)]
        simp
      have c3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by
        rw [Nat.cast_sub (show 3 ≤ m by omega)]
        simp
      have c4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by
        rw [Nat.cast_sub (show 4 ≤ m by omega)]
        simp
      rw [c1, c3, c4]
      have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · rw [if_neg (show ¬ (m - 1) % 3 = 0 by omega),
          if_pos (show (m - 3) % 3 = 0 by omega),
          if_neg (show ¬ (m - 4) % 3 = 0 by omega), if_pos hm0]
        ring
      · rw [if_pos (show (m - 1) % 3 = 0 by omega),
          if_neg (show ¬ (m - 3) % 3 = 0 by omega),
          if_pos (show (m - 4) % 3 = 0 by omega),
          if_neg (show ¬ m % 3 = 0 by omega)]
        ring
      · rw [if_neg (show ¬ (m - 1) % 3 = 0 by omega),
          if_neg (show ¬ (m - 3) % 3 = 0 by omega),
          if_neg (show ¬ (m - 4) % 3 = 0 by omega),
          if_neg (show ¬ m % 3 = 0 by omega)]
        ring
  simp only [A047271, Nat.add_sub_cancel]
  rw [ha_formula n, hb_formula n]
