import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-21-6*cos(2*(n+1)*π/3)-2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047342.P16266728721177832982.correct : A047342.P16266728721177832982.Spec := by
  intro n
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have ht1 : 2 * Real.sqrt (3 : ℝ) * (Real.sqrt 3 / 2) = 3 := by
    linear_combination hss
  have ht2 : 2 * Real.sqrt (3 : ℝ) * (-(Real.sqrt 3 / 2)) = -3 := by
    linear_combination -hss
  have hr0 : A047342.P2366620083164869497.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hr1 : A047342.P2366620083164869497.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hr2 : A047342.P2366620083164869497.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hr3 : A047342.P2366620083164869497.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hstep : ∀ n : ℕ, 4 ≤ n →
      A047342.P2366620083164869497.a n =
        A047342.P2366620083164869497.a (n - 1) +
        A047342.P2366620083164869497.a (n - 3) -
        A047342.P2366620083164869497.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 4, 7]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by exact hn)
    simpa [A047342.P2366620083164869497.a, h1, h3, h4] using h
  have key : ∀ n : ℕ,
      ((((21 * (n + 1) : ℤ) - 21 : ℝ) - 6 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        2 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9) =
      ((A047342.P2366620083164869497.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, ht1, hr0]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, ht2, hr1]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hr2]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, ht1, hr3]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih0 := ih m (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih3 := ih (m + 3) (by omega)
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [ep4, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [ep3, Real.cos_add_two_pi, Real.sin_add_two_pi] at ih3
        have hstepm := hstep (m + 4) (by omega)
        rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
          show m + 4 - 4 = m by omega] at hstepm
        rw [hstepm]
        push_cast at ih0 ih1 ih3 ⊢
        linear_combination ih1 + ih3 - ih0
  simpa [P16266728721177832982.a, A047342] using key n
