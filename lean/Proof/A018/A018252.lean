import Prog.A018.A0182
import Proof.A141.A141468
import Mathlib.Tactic

/-! The canonical program of A018252 is `A141468(2+n)`: A141468, 0 together with the nonprime numbers, without its
first term. The anchor of A141468 gives its terms. -/

@[simp]
theorem index_shift (m : ℕ) : 2 + m - 1 = m + 1 := by
  omega

set_option maxHeartbeats 0 in
/-- The nonprime numbers 1, 4, 6, 8, 9, ...: the natural numbers that are not prime, counted from 0, without the
first of them, 0. -/
theorem A018252.anchor (n : ℕ) (hn : 1 ≤ n) : A018252 n = (Nat.nth (fun k => ¬ k.Prime) n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [A018252, A018252.P12209368398324920531.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [A141468.anchor _ (by omega), index_shift]

#print axioms A018252.anchor
