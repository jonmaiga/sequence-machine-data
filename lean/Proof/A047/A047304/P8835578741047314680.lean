import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A067761(n+1)/5` -/
theorem A047304.P8835578741047314680.correct : A047304.P8835578741047314680.Spec := by
  have key : ∀ m : ℕ, (A067761.P4795784631609582241.a m : ℚ) =
      5 * ((m : ℚ) + ⌊((m : ℚ) + 6) / 6⌋) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 6
      · interval_cases m <;> simp [A067761.P4795784631609582241.a,
          SequenceMachineLib.rec_of_lt] <;> norm_num
      · push_neg at hm
        have hrec : A067761.P4795784631609582241.a m =
            A067761.P4795784631609582241.a (m - 6) + 35 := by
          have hlen : ([5, 10, 15, 20, 25, 30] : List ℕ).length ≤ m := by
            simpa using hm
          unfold A067761.P4795784631609582241.a
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          have hlt : m - 6 < m := by omega
          simp [hlt]
        have hm6cast : (((m - 6 : ℕ) : ℚ)) = (m : ℚ) - 6 := by
          rw [Nat.cast_sub hm]
          norm_num
        have harg : (((m - 6 : ℕ) : ℚ) + 6) / 6 = (m : ℚ) / 6 := by
          rw [hm6cast]
          ring
        have hfloor : ⌊((m : ℚ) + 6) / 6⌋ = ⌊(m : ℚ) / 6⌋ + 1 := by
          have h : ((m : ℚ) + 6) / 6 = (m : ℚ) / 6 + 1 := by ring
          rw [h, Int.floor_add_one]
        have ih' := ih (m - 6) (by omega)
        rw [harg] at ih'
        rw [hrec]
        push_cast
        rw [ih', hfloor, hm6cast]
        push_cast
        ring
  intro n
  simp only [P8835578741047314680.a, SequenceMachineLib.memo_apply,
    A047304, A067761, P14150596688592635380.a, Nat.add_sub_cancel]
  push_cast
  rw [key n]
  ring
