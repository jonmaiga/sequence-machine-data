import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((7*(n+1)-3)/5)` -/
theorem A047332.P17677539009324938838.correct : A047332.P17677539009324938838.Spec := by
  intro n
  have key : ∀ k, (A047332.P15799004001134296057.a k : ℤ) =
      ⌊((7 * (k + 1) : ℤ) - 3 : ℚ) / 5⌋ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;>
          norm_num [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
      · obtain ⟨m, rfl⟩ : ∃ m, k = 5 + m := ⟨k - 5, by omega⟩
        have hrec : A047332.P15799004001134296057.a (5 + m) =
            A047332.P15799004001134296057.a m + 7 := by
          unfold A047332.P15799004001134296057.a
          rw [SequenceMachineLib.rec_of_le [0, 2, 3, 5, 6]
            (fun n a => a (n - 5) + 7) (Nat.le_add_right 5 m)]
          have hm1 : 5 + m - 5 = m := by omega
          have hm2 : m < 5 + m := by omega
          simp only [hm1, if_pos hm2]
        have ihm := ih m (by omega)
        simp only [hrec, Nat.cast_add, Nat.cast_ofNat, ihm]
        symm
        rw [Int.floor_eq_iff]
        have h1 := Int.floor_le (((7 * (m + 1) : ℤ) - 3 : ℚ) / 5)
        have h2 := Int.lt_floor_add_one (((7 * (m + 1) : ℤ) - 3 : ℚ) / 5)
        push_cast at h1 h2 ⊢
        constructor <;> linarith
  simp only [P17677539009324938838.a, A047332, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  exact (key n).symm
