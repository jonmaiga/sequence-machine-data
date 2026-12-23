import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n+2)%2]+3*n` -/
theorem A047345.P14887670304278103792.correct : A047345.P14887670304278103792.Spec := by
  have hpair : ∀ n, (∑ j ∈ Finset.range (n + 1), (j + 2) % 2 = (n + 1) / 2) ∧ (∑ j ∈ Finset.range (n + 1 + 1), (j + 2) % 2 = (n + 1 + 1) / 2) := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩ <;> simp [Finset.sum_range_succ]
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [Finset.sum_range_succ, ih.2]
        omega
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), (j + 2) % 2 = (n + 1) / 2 := fun n => (hpair n).1
  intro n
  simp only [P14887670304278103792.a, P14887670304278103792.f1, A047345, A047345.P6949138983340683766.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [hsum (k + k)]
    have hd : (k + k + 1) / 2 = k := by omega
    rw [hd]
    symm
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  · subst hk
    rw [hsum (2 * k + 1)]
    have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hd]
    symm
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
