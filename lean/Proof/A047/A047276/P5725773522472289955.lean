import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*(n+1)+floor((n+1)/2)-1` -/
theorem A047276.P5725773522472289955.correct : A047276.P5725773522472289955.Spec := by
  have key : ∀ m, A047276.P16660168488954150378.a m =
        (3 * (m + 1) : ℤ) + ⌊(m + 1 : ℚ) / 2⌋ - 1 := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m = 0
    · subst hm
      have hb0 : A047276.P16660168488954150378.a 0 = 2 := by
        show SequenceMachineLib.rec [(2 : ℤ)]
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) 0 = 2
        simpa using SequenceMachineLib.rec_of_lt [(2 : ℤ)]
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by decide)
      rw [hb0]
      simp only [Nat.cast_zero, Nat.cast_one]
      have hf : ⌊((0 : ℚ) + 1) / 2⌋ = (0 : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num, by norm_num⟩
      rw [hf]
      norm_num
    · have hmpos : 1 ≤ m := by omega
      have hfloor : ⌊((m : ℚ) + 1) / 2⌋ + ⌊(m : ℚ) / 2⌋ = (m : ℤ) := by
        have h1 : 2 * ⌊(m : ℚ) / 2⌋ ≤ (m : ℤ) := by
          have h := Int.floor_le ((m : ℚ) / 2)
          have h' : (2 : ℚ) * (⌊(m : ℚ) / 2⌋ : ℚ) ≤ (m : ℚ) := by linarith
          exact_mod_cast h'
        have h2 : (m : ℤ) < 2 * ⌊(m : ℚ) / 2⌋ + 2 := by
          have h := Int.lt_floor_add_one ((m : ℚ) / 2)
          have h' : (m : ℚ) < 2 * (⌊(m : ℚ) / 2⌋ : ℚ) + 2 := by linarith
          exact_mod_cast h'
        have h3 : 2 * ⌊((m : ℚ) + 1) / 2⌋ ≤ (m : ℤ) + 1 := by
          have h := Int.floor_le (((m : ℚ) + 1) / 2)
          have h' : (2 : ℚ) * (⌊((m : ℚ) + 1) / 2⌋ : ℚ) ≤ (m : ℚ) + 1 := by linarith
          exact_mod_cast h'
        have h4 : (m : ℤ) + 1 < 2 * ⌊((m : ℚ) + 1) / 2⌋ + 2 := by
          have h := Int.lt_floor_add_one (((m : ℚ) + 1) / 2)
          have h' : (m : ℚ) + 1 < 2 * (⌊((m : ℚ) + 1) / 2⌋ : ℚ) + 2 := by linarith
          exact_mod_cast h'
        omega
      have hstep : A047276.P16660168488954150378.a m =
          (7 * (m + 1) : ℤ) - A047276.P16660168488954150378.a (m - 1) - 6 := by
        have hle : [(2 : ℤ)].length ≤ m := by
          show 1 ≤ m
          omega
        show SequenceMachineLib.rec [(2 : ℤ)]
            (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) m =
          (7 * (m + 1) : ℤ) - A047276.P16660168488954150378.a (m - 1) - 6
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        dsimp only []
        rw [if_pos (show m - 1 < m by omega)]
        rfl
      rw [hstep, ih (m - 1) (by omega)]
      simp only [Nat.cast_sub hmpos, Nat.cast_one]
      have hB : ((m : ℚ) - 1 + 1) / 2 = (m : ℚ) / 2 := by ring
      rw [hB]
      omega
  intro n
  simp only [P5725773522472289955.a, SequenceMachineLib.memo_apply, A047276,
    Nat.add_sub_cancel]
  exact (key n).symm
