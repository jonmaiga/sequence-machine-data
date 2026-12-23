import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-4)+7` with `a(0)=0, a(1)=2, a(2)=4, a(3)=5` -/
theorem A047379.P6318181294104606109.correct : A047379.P6318181294104606109.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [P6318181294104606109.a, A047379, A047379.P17549480005259058231.a,
          SequenceMachineLib.rec, SequenceMachineLib.recWF]
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hm : m < m + 4 := by omega
      have IHm := IH m hm
      have hrec : P6318181294104606109.a (m + 4) = P6318181294104606109.a m + 7 := by
        have hle : ([0, 2, 4, 5] : List ℕ).length ≤ m + 4 := by
          show 4 ≤ m + 4
          omega
        have h := SequenceMachineLib.rec_of_le [0, 2, 4, 5] (fun n a => a (n - 4) + 7) hle
        unfold P6318181294104606109.a
        rw [h]
        simp only [Nat.add_sub_cancel]
        rw [if_pos hm]
      rw [hrec]
      push_cast
      rw [IHm]
      simp only [A047379, A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply,
        Nat.add_sub_cancel]
      rw [← Int.floor_add_intCast]
      congr 1
      push_cast
      ring
