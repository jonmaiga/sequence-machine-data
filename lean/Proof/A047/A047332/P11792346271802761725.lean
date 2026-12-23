import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(lcm(7, 14*n)/10)` -/
theorem A047332.P11792346271802761725.correct : A047332.P11792346271802761725.Spec := by
  intro n
  have hlcm : ∀ k : ℕ, Nat.lcm 7 (14 * k) = 14 * k := by
    intro k
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact ⟨2 * k, by ring⟩
      · exact dvd_refl _
    · exact Nat.dvd_lcm_right 7 (14 * k)
  have key : ∀ m : ℕ, ⌈14 * (m : ℚ) / 10⌉ = (P15799004001134296057.a m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [P15799004001134296057.a, SequenceMachineLib.rec_of_lt, Int.ceil_eq_iff] <;> decide
      · have hm5 : m - 5 < m := by omega
        have hb : P15799004001134296057.a m = P15799004001134296057.a (m - 5) + 7 := by
          have hlen : ([0, 2, 3, 5, 6] : List ℕ).length ≤ m := by
            show 5 ≤ m
            omega
          simp only [P15799004001134296057.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp only [hm5, if_true]
        have hcast : (((m - 5 : ℕ) : ℚ)) = (m : ℚ) - 5 := by
          rw [Nat.cast_sub (by omega : 5 ≤ m)]
          norm_num
        have hceil : ⌈14 * (m : ℚ) / 10⌉ = ⌈14 * (((m - 5 : ℕ) : ℚ)) / 10⌉ + 7 := by
          rw [hcast, Int.ceil_eq_iff]
          have h1 := Int.le_ceil (14 * ((m : ℚ) - 5) / 10)
          have h2 := Int.ceil_lt_add_one (14 * ((m : ℚ) - 5) / 10)
          push_cast
          constructor <;> linarith
        rw [hb]
        push_cast
        rw [← IH (m - 5) hm5]
        exact hceil
  simp only [P11792346271802761725.a, SequenceMachineLib.memo_apply, A047332, Nat.add_sub_cancel]
  rw [hlcm n]
  push_cast
  exact key n
