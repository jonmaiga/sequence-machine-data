import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-7-2*cos(2*(n+1)*π/3))/3` -/
theorem A047244.P16771565995508843100.correct : A047244.P16771565995508843100.Spec := by
  intro n
  have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : (2 * Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hc4 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have e : (4 * Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hc6 : Real.cos (6 * Real.pi / 3) = 1 := by
    simp [show (6 * Real.pi / 3) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hc8 : Real.cos (8 * Real.pi / 3) = -1 / 2 := by
    simp [show (8 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi, hc2]
  have ha0 : A047244.P6841592920032044211.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have ha1 : A047244.P6841592920032044211.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have ha2 : A047244.P6841592920032044211.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have ha3 : A047244.P6841592920032044211.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047244.P6841592920032044211.a] using h
  have key : ∀ n, (A047244.P6841592920032044211.a n : ℝ) = (((6 * (n + 1) : ℤ) - 7 : ℝ) - 2 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [ha0]; norm_num [hc2]
        · rw [ha1]; norm_num [hc4]
        · rw [ha2]; norm_num [hc6]
        · rw [ha3]; norm_num [hc8]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hrec : A047244.P6841592920032044211.a (m + 4) = A047244.P6841592920032044211.a (m + 3) + A047244.P6841592920032044211.a (m + 1) - A047244.P6841592920032044211.a m := by
          have hlen : ([0, 2, 3, 6] : List ℤ).length ≤ m + 4 := by
            rw [show ([0, 2, 3, 6] : List ℤ).length = 4 from rfl]; omega
          have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4) hlen
          have e1 : m + 4 - 1 = m + 3 := by omega
          have e3 : m + 4 - 3 = m + 1 := by omega
          have e4 : m + 4 - 4 = m := by omega
          have l1 : m + 3 < m + 4 := by omega
          have l2 : m + 1 < m + 4 := by omega
          have l3 : m < m + 4 := by omega
          simpa [A047244.P6841592920032044211.a, e1, e3, e4, l1, l2, l3] using h
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have hrecR : (A047244.P6841592920032044211.a (m + 4) : ℝ) = (A047244.P6841592920032044211.a (m + 3) : ℝ) + (A047244.P6841592920032044211.a (m + 1) : ℝ) - (A047244.P6841592920032044211.a m : ℝ) := by
          simp [hrec]
        rw [hrecR, ih3, ih1, ih0]
        push_cast
        have hp1 : Real.cos ((2 * ((m : ℝ) + 3 + 1)) * Real.pi / 3) = Real.cos ((2 * ((m : ℝ) + 1)) * Real.pi / 3) := by
          have e : (2 * ((m : ℝ) + 3 + 1)) * Real.pi / 3 = (2 * ((m : ℝ) + 1)) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.cos_add_two_pi]
        have hp2 : Real.cos ((2 * ((m : ℝ) + 4 + 1)) * Real.pi / 3) = Real.cos ((2 * ((m : ℝ) + 1 + 1)) * Real.pi / 3) := by
          have e : (2 * ((m : ℝ) + 4 + 1)) * Real.pi / 3 = (2 * ((m : ℝ) + 1 + 1)) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.cos_add_two_pi]
        rw [hp1, hp2]
        ring
  simp only [A047244.P16771565995508843100.a, SequenceMachineLib.memo_apply, A047244, Nat.add_sub_cancel]
  exact (key n).symm
