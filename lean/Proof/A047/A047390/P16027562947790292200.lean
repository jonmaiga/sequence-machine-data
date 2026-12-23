import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `1/3*(7*(n+1)-6-A049347(n))` -/
theorem A047390.P16027562947790292200.correct : A047390.P16027562947790292200.Spec := by
  show ∀ n, P16027562947790292200.a n = (A047390 (n + 1) : ℚ)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < 3
    · interval_cases n <;> simp [P16027562947790292200.a, A047390, A047390.P16633236360033250436.a, A049347, A049347.P9996747395155426839.a] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hper : A049347 (k + 3) = A049347 k := by
        unfold A049347 A049347.P9996747395155426839.a
        simp only [SequenceMachineLib.memo_apply]
        have hmod : (k + 3 + 2) % 3 = (k + 2) % 3 := by omega
        rw [hmod]
      have hrec : A047390.P16633236360033250436.a (k + 3) = A047390.P16633236360033250436.a k + 7 := by
        simp only [A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply]
        have heq : (((k + 3 : ℕ) : ℚ)) / 3 = ((k : ℚ)) / 3 + 1 := by
          push_cast
          ring
        rw [heq, Int.ceil_add_one]
        push_cast
        ring
      have ih' := ih k (by omega)
      have hA : (A047390 (k + 3 + 1) : ℚ) = (A047390 (k + 1) : ℚ) + 7 := by
        simp [A047390, hrec, show k + 3 + 1 - 1 = k + 3 by omega, show k + 1 - 1 = k by omega]
      have hL : P16027562947790292200.a (k + 3) = P16027562947790292200.a k + 7 := by
        simp only [P16027562947790292200.a, SequenceMachineLib.memo_apply]
        rw [hper]
        push_cast
        ring
      rw [hL, ih', hA]
