import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4` -/
theorem A047201.P16887124220134305265.correct : A047201.P16887124220134305265.Spec := by
  have h0 : P16887124220134305265.a 0 = 1 := by
    have hlen0 : (0 : ℕ) < [1, 2, 3, 4].length := by decide
    unfold P16887124220134305265.a
    rw [SequenceMachineLib.rec_of_lt _ _ hlen0] <;> rfl
  have h1 : P16887124220134305265.a 1 = 2 := by
    have hlen1 : (1 : ℕ) < [1, 2, 3, 4].length := by decide
    unfold P16887124220134305265.a
    rw [SequenceMachineLib.rec_of_lt _ _ hlen1] <;> rfl
  have h2 : P16887124220134305265.a 2 = 3 := by
    have hlen2 : (2 : ℕ) < [1, 2, 3, 4].length := by decide
    unfold P16887124220134305265.a
    rw [SequenceMachineLib.rec_of_lt _ _ hlen2] <;> rfl
  have h3 : P16887124220134305265.a 3 = 4 := by
    have hlen3 : (3 : ℕ) < [1, 2, 3, 4].length := by decide
    unfold P16887124220134305265.a
    rw [SequenceMachineLib.rec_of_lt _ _ hlen3] <;> rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [h0, h1, h2, h3, A047201, P7922111329250007855.a] <;> decide
    · push_neg at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have hrec : P16887124220134305265.a (k + 4) = 5 + P16887124220134305265.a k := by
        have hlen : [1, 2, 3, 4].length ≤ k + 4 := by simp <;> omega
        unfold P16887124220134305265.a
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only
        rw [if_pos (by omega)] <;> try rw [show k + 4 - 4 = k by omega]
      have ihk := ih k (by omega)
      have hB : A047201 (k + 4 + 1) = 5 + A047201 (k + 1) := by
        unfold A047201 P7922111329250007855.a
        simp only [SequenceMachineLib.memo_apply]
        rw [show k + 4 + 1 - 1 = k + 4 by omega, show k + 1 - 1 = k by omega]
        push_cast
        have hf : ∀ x : ℚ, ⌊(x + 4) / 4⌋ = ⌊x / 4⌋ + 1 := by
          intro x
          rw [show (x + 4) / 4 = x / 4 + 1 by ring]
          simp
        simp only [hf]
        ring
      rw [hrec]
      push_cast
      rw [ihk]
      exact hB.symm
