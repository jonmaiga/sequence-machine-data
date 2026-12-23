import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, 3*n)+3` -/
theorem A047257.P10124690004275523464.correct : A047257.P10124690004275523464.Spec := by
  intro n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hxore : Nat.xor 1 (3 * (k + k)) = 3 * (k + k) + 1 := by
      have hev : Even (3 * (k + k)) := ⟨3 * k, by ring⟩
      simpa [Nat.xor_comm] using (Nat.xor_one_of_even hev : Nat.xor (3 * (k + k)) 1 = 3 * (k + k) + 1)
    have hx3 : Nat.xor 1 (3 * (k + k)) + 3 = 3 * (k + k) + 4 := by omega
    have hp : (-1 : ℤ) ^ ((k + k) + 1) = -1 := by
      rw [show (k + k) + 1 = 2 * k + 1 by ring, pow_succ, pow_mul]
      simp
    simp only [P10124690004275523464.a, A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hx3, hp]
    push_cast
    ring
  · subst hk
    have hxore : Nat.xor 1 (3 * (2 * k + 1)) = 3 * (2 * k + 1) - 1 := by
      have hodd : Odd (3 * (2 * k + 1)) := ⟨3 * k + 1, by ring⟩
      simpa [Nat.xor_comm] using (Nat.xor_one_of_odd hodd : Nat.xor (3 * (2 * k + 1)) 1 = 3 * (2 * k + 1) - 1)
    have hx3 : Nat.xor 1 (3 * (2 * k + 1)) + 3 = 3 * (2 * k + 1) + 2 := by omega
    have hp : (-1 : ℤ) ^ ((2 * k + 1) + 1) = 1 := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring, pow_mul]
      simp
    simp only [P10124690004275523464.a, A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hx3, hp]
    push_cast
    ring
