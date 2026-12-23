import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(3*(n+1)-3+cos(π*(n+1)/2))/2` -/
theorem A047273.P7576954966226836357.correct : A047273.P7576954966226836357.Spec := by
  have hb0 : A047273.P5050912492785340480.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hb1 : A047273.P5050912492785340480.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hb2 : A047273.P5050912492785340480.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hb3 : A047273.P5050912492785340480.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hstep : ∀ n, 4 ≤ n → A047273.P5050912492785340480.a n =
      2 * A047273.P5050912492785340480.a (n - 1) - 2 * A047273.P5050912492785340480.a (n - 2) +
      2 * A047273.P5050912492785340480.a (n - 3) - A047273.P5050912492785340480.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [A047273.P5050912492785340480.a, (show n - 1 < n by omega), (show n - 2 < n by omega),
      (show n - 3 < n by omega), (show n - 4 < n by omega)] using h
  have hcos_half : ∀ x : ℝ, Real.cos (x + Real.pi / 2) = -Real.sin x := by
    intro x
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hsin_pi : ∀ x : ℝ, Real.sin (x + Real.pi) = -Real.sin x := by
    intro x
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi]
    ring
  have hcos_pi : ∀ x : ℝ, Real.cos (x + Real.pi) = -Real.cos x := fun x => Real.cos_add_pi x
  have key : ∀ n, (A047273.P5050912492785340480.a n : ℝ) =
      (3 * (n : ℝ) + Real.cos (Real.pi * ((n : ℝ) + 1) / 2)) / 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0]
          have e : Real.pi * (((0 : ℕ) : ℝ) + 1) / 2 = Real.pi / 2 := by
            push_cast
            ring
          rw [e, Real.cos_pi_div_two]
          norm_num
        · rw [hb1]
          have e : Real.pi * (((1 : ℕ) : ℝ) + 1) / 2 = Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_pi]
          norm_num
        · rw [hb2]
          have e : Real.pi * (((2 : ℕ) : ℝ) + 1) / 2 = Real.pi / 2 + Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_pi, Real.cos_pi_div_two]
          norm_num
        · rw [hb3]
          have e : Real.pi * (((3 : ℕ) : ℝ) + 1) / 2 = 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih2 := ih (m + 2) (by omega)
        have ih3 := ih (m + 3) (by omega)
        push_cast at ih0
        push_cast at ih1
        push_cast at ih2
        push_cast at ih3
        have hrec := hstep (m + 4) (by omega)
        simp only [(show m + 4 - 1 = m + 3 by omega), (show m + 4 - 2 = m + 2 by omega),
          (show m + 4 - 3 = m + 1 by omega), (show m + 4 - 4 = m by omega)] at hrec
        have hrecR : (A047273.P5050912492785340480.a (m + 4) : ℝ) =
            2 * (A047273.P5050912492785340480.a (m + 3) : ℝ) -
            2 * (A047273.P5050912492785340480.a (m + 2) : ℝ) +
            2 * (A047273.P5050912492785340480.a (m + 1) : ℝ) -
            (A047273.P5050912492785340480.a m : ℝ) := by exact_mod_cast hrec
        have hc1 : Real.cos (Real.pi * (((m : ℝ) + 1) + 1) / 2) =
            -Real.sin (Real.pi * ((m : ℝ) + 1) / 2) := by
          have e : Real.pi * (((m : ℝ) + 1) + 1) / 2 =
              Real.pi * ((m : ℝ) + 1) / 2 + Real.pi / 2 := by ring
          rw [e, hcos_half]
        have hc2 : Real.cos (Real.pi * (((m : ℝ) + 2) + 1) / 2) =
            -Real.cos (Real.pi * ((m : ℝ) + 1) / 2) := by
          have e : Real.pi * (((m : ℝ) + 2) + 1) / 2 =
              Real.pi * ((m : ℝ) + 1) / 2 + Real.pi := by ring
          rw [e, hcos_pi]
        have hc3 : Real.cos (Real.pi * (((m : ℝ) + 3) + 1) / 2) =
            Real.sin (Real.pi * ((m : ℝ) + 1) / 2) := by
          have e : Real.pi * (((m : ℝ) + 3) + 1) / 2 =
              Real.pi * ((m : ℝ) + 1) / 2 + Real.pi + Real.pi / 2 := by ring
          rw [e, hcos_half, hsin_pi, neg_neg]
        have hc4 : Real.cos (Real.pi * (((m : ℝ) + 4) + 1) / 2) =
            Real.cos (Real.pi * ((m : ℝ) + 1) / 2) := by
          have e : Real.pi * (((m : ℝ) + 4) + 1) / 2 =
              Real.pi * ((m : ℝ) + 1) / 2 + Real.pi + Real.pi := by ring
          rw [e, hcos_pi, hcos_pi, neg_neg]
        push_cast
        rw [hrecR, ih0, ih1, ih2, ih3, hc1, hc2, hc3, hc4]
        ring
  intro n
  simp only [P7576954966226836357.a, SequenceMachineLib.memo_apply, A047273, Nat.add_sub_cancel]
  rw [key n]
  push_cast
  ring
