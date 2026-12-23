import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5+a(n-2)` with `a(0)=0, a(1)=3` -/
theorem A047218.P7764634994739696990.correct : A047218.P7764634994739696990.Spec := by
  show ∀ n, (P7764634994739696990.a n : ℤ) = A047218 (n + 1)
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 2
  · interval_cases n
    · have ha0 : P7764634994739696990.a 0 = 0 := by
        simp [P7764634994739696990.a, SequenceMachineLib.rec_of_lt]
      rw [ha0]
      norm_num [A047218, A047218.P12362791311827323868.a]
    · have ha1 : P7764634994739696990.a 1 = 3 := by
        simp [P7764634994739696990.a, SequenceMachineLib.rec_of_lt]
      rw [ha1]
      norm_num [A047218, A047218.P12362791311827323868.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm := ih m (by omega)
    have hlen : ([0, 3] : List ℕ).length ≤ m + 2 := by
      show 2 ≤ m + 2
      omega
    have ha : P7764634994739696990.a (m + 2) = 5 + P7764634994739696990.a m := by
      unfold P7764634994739696990.a
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp
    have hR : A047218 (m + 2 + 1) = A047218 (m + 1) + 5 := by
      have harg : (5 * ((m : ℚ) + 2 + 1) / 2 : ℚ) =
          (5 * ((m : ℚ) + 1) / 2) + ((5 : ℤ) : ℚ) := by
        push_cast
        ring
      have hfloor : ⌊5 * ((m : ℚ) + 2 + 1) / 2⌋ =
          ⌊5 * ((m : ℚ) + 1) / 2⌋ + 5 := by
        rw [harg, Int.floor_add_intCast]
      unfold A047218 A047218.P12362791311827323868.a
      simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      push_cast
      rw [hfloor]
      ring
    calc (P7764634994739696990.a (m + 2) : ℤ) =
          5 + (P7764634994739696990.a m : ℤ) := by
          rw [ha]
          push_cast
          ring
         _ = 5 + A047218 (m + 1) := by rw [hm]
         _ = A047218 (m + 2 + 1) := by rw [hR]; ring
