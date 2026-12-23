import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-2)` with `a(0)=1, a(1)=4` -/
theorem A047346.P10034429980946872406.correct : A047346.P10034429980946872406.Spec := by
  intro n
  have ha0 : P10034429980946872406.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 4] : List ℕ) (fun n a => 7 + a (n - 2)) 0 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([1, 4] : List ℕ).length by decide)]
    decide
  have ha1 : P10034429980946872406.a 1 = 4 := by
    show SequenceMachineLib.rec ([1, 4] : List ℕ) (fun n a => 7 + a (n - 2)) 1 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([1, 4] : List ℕ).length by decide)]
    decide
  have hR : ∀ k : ℕ, A047346 (k + 1) = ⌊((7 * (k + 1) : ℤ) - 5 : ℚ) / 2⌋ := by
    intro k
    simp [A047346, P15338646507102872476.a]
  have hstep : ∀ m : ℕ, P10034429980946872406.a (m + 2) = 7 + P10034429980946872406.a m := by
    intro m
    show SequenceMachineLib.rec ([1, 4] : List ℕ) (fun n a => 7 + a (n - 2)) (m + 2) = 7 + SequenceMachineLib.rec ([1, 4] : List ℕ) (fun n a => 7 + a (n - 2)) m
    have hlen : ([1, 4] : List ℕ).length ≤ m + 2 := by
      have h2 : ([1, 4] : List ℕ).length = 2 := rfl
      omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show m < m + 2 by omega]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · rw [ha0, hR 0]
        symm
        rw [Int.floor_eq_iff]
        norm_num
      · rw [ha1, hR 1]
        symm
        rw [Int.floor_eq_iff]
        norm_num
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have ihm := ih m (by omega)
      rw [hstep m]
      push_cast
      rw [ihm, hR m, hR (m + 2)]
      conv_lhs => rw [add_comm]
      rw [← Int.floor_add_intCast]
      congr 1
      push_cast
      ring
