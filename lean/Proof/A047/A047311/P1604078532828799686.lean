import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)+3-12*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047311.P1604078532828799686.correct : A047311.P1604078532828799686.Spec := by
  intro n
  have hcos23 : Real.cos (2 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring
  have hs_sq : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hsqrtterm : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    have e : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hs_sq]
    norm_num
  have hsqrtterm_neg : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    have e : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -(2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ))) := by ring
    rw [e, hs_sq]
    norm_num
  have hB0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    show SequenceMachineLib.rec ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 4
    simpa using h
  have hB1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    show SequenceMachineLib.rec ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 5
    simpa using h
  have hB2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    show SequenceMachineLib.rec ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 6
    simpa using h
  have hB3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    show SequenceMachineLib.rec ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 11
    simpa using h
  have hBstep : ∀ t : ℕ, A047311.P14346593823484831739.a (t + 4) =
      A047311.P14346593823484831739.a (t + 3) +
        A047311.P14346593823484831739.a (t + 1) -
        A047311.P14346593823484831739.a t := by
    intro t
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := t + 4) (by
        show 4 ≤ t + 4
        omega)
    show SequenceMachineLib.rec ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (t + 4) = _
    rw [h]
    dsimp only
    have e1 : t + 4 - 1 = t + 3 := by omega
    have e2 : t + 4 - 3 = t + 1 := by omega
    have e3 : t + 4 - 4 = t := by omega
    rw [e1, e2, e3]
    rw [if_pos (by omega : t + 3 < t + 4), if_pos (by omega : t + 1 < t + 4),
      if_pos (by omega : t < t + 4)]
    rfl
  have hmain : ∀ n : ℕ, (A047311.P14346593823484831739.a n : ℝ) =
      ((21 * (n + 1) + 3 : ℝ) -
        12 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) *
          Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hB0]
          simp only [Nat.cast_zero]
          have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
          rw [eang, hcos23, hsin23, hsqrtterm]
          norm_num
        · rw [hB1]
          simp only [Nat.cast_one]
          have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
          rw [eang, hcos43, hsin43, hsqrtterm_neg]
          norm_num
        · rw [hB2]
          simp only [Nat.cast_ofNat]
          have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
          rw [eang, Real.cos_two_pi, Real.sin_two_pi]
          norm_num
        · rw [hB3]
          simp only [Nat.cast_ofNat]
          have eang : 2 * ((3 : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by ring
          rw [eang, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23,
            hsqrtterm]
          norm_num
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 4 := ⟨n - 4, by omega⟩
        rw [hBstep t, Int.cast_sub, Int.cast_add, ih (t + 3) (by omega),
          ih (t + 1) (by omega), ih t (by omega)]
        push_cast
        have eang1 : ((2 * ((t + 4) + 1) : ℝ) * Real.pi / 3) =
            ((2 * ((t + 1) + 1) : ℝ) * Real.pi / 3) + 2 * Real.pi := by
          push_cast
          ring
        have eang2 : ((2 * ((t + 3) + 1) : ℝ) * Real.pi / 3) =
            ((2 * (t + 1) : ℝ) * Real.pi / 3) + 2 * Real.pi := by
          push_cast
          ring
        rw [eang1, Real.cos_add_two_pi, Real.sin_add_two_pi, eang2,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
        ring
  have ha : P1604078532828799686.a n =
      ((21 * (n + 1) + 3 : ℝ) -
        12 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) *
          Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 := rfl
  have hA : A047311 (n + 1) = A047311.P14346593823484831739.a n := rfl
  rw [ha, hA, hmain n]
