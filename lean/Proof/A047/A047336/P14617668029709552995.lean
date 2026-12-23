import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*floor((n+1)/2)+(-1)^(n+2)` -/
theorem A047336.P14617668029709552995.correct : A047336.P14617668029709552995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hb0 : A047336.P15188184093084542706.a 0 = 1 := by
      unfold A047336.P15188184093084542706.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
      rfl
    have hb1 : A047336.P15188184093084542706.a 1 = 6 := by
      unfold A047336.P15188184093084542706.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
      rfl
    by_cases h2 : n < 2
    · interval_cases n
      · simp only [P14617668029709552995.a, SequenceMachineLib.memo_apply, A047336, Nat.add_sub_cancel, hb0]
        norm_num
      · simp only [P14617668029709552995.a, SequenceMachineLib.memo_apply, A047336, Nat.add_sub_cancel, hb1]
        norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have ihk := ih k (by omega)
      have hb : A047336.P15188184093084542706.a (k + 2) = A047336.P15188184093084542706.a k + 7 := by
        have hlen : ([1, 6] : List ℕ).length ≤ k + 2 := by
          show 2 ≤ k + 2
          omega
        unfold A047336.P15188184093084542706.a
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp only [Nat.add_sub_cancel]
        rw [if_pos (by omega : k < k + 2)]
      have hfloor : ⌊(((k + 2 : ℕ) : ℚ) + 1) / 2⌋ = ⌊((k : ℚ) + 1) / 2⌋ + 1 := by
        have heq : (((k + 2 : ℕ) : ℚ) + 1) / 2 = ((k : ℚ) + 1) / 2 + 1 := by
          push_cast
          ring
        rw [heq, Int.floor_add_one]
      have hpow : (-1 : ℤ) ^ (k + 2 + 2) = (-1 : ℤ) ^ (k + 2) := by
        rw [pow_add (-1 : ℤ) (k + 2) 2]
        simp
      simp only [P14617668029709552995.a, SequenceMachineLib.memo_apply, A047336, Nat.add_sub_cancel] at ihk ⊢
      rw [hfloor, hpow, hb]
      push_cast
      linear_combination ihk
