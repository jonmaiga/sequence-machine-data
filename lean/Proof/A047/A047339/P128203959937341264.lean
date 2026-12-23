import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-15-12*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047339.P128203959937341264.correct : A047339.P128203959937341264.Spec := by
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hb0 : P14315633760646662671.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 9]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hb1 : P14315633760646662671.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 9]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hb2 : P14315633760646662671.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 9]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hb3 : P14315633760646662671.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 9]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hstep : ∀ m : ℕ, 4 ≤ m →
      P14315633760646662671.a m =
        P14315633760646662671.a (m - 1) + P14315633760646662671.a (m - 3) -
          P14315633760646662671.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2, 3, 4, 9]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by norm_num; omega)
    unfold P14315633760646662671.a
    rw [h]
    dsimp only
    rw [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega),
      if_pos (show m - 4 < m by omega)]
  have hb : ∀ m : ℕ, P14315633760646662671.a m =
      7 * ((m / 3 : ℕ) : ℤ) + 2 + ((m % 3 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
        · rw [hb2]; norm_num
        · rw [hb3]; norm_num
      · have hm4 : 4 ≤ m := by omega
        rw [hstep m hm4, ih (m - 1) (by omega), ih (m - 3) (by omega),
          ih (m - 4) (by omega)]
        omega
  have hdef : ∀ m : ℕ, P128203959937341264.a m =
      (((21 * ((m : ℝ) + 1) - 15) -
        12 * Real.cos ((2 * ((m : ℝ) + 1)) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) *
          Real.sin ((2 * ((m : ℝ) + 1)) * Real.pi / 3)) / 9) := by
    intro m; simp only [P128203959937341264.a, SequenceMachineLib.memo_apply]; push_cast; ring
  have hdiv : (3 * k + r) / 3 = k := by omega
  have hmod : (3 * k + r) % 3 = r := by omega
  have hR : (A047339 (3 * k + r + 1) : ℝ) = 7 * (k : ℝ) + 2 + (r : ℝ) := by
    have hAeq : A047339 (3 * k + r + 1) = P14315633760646662671.a (3 * k + r) := rfl
    rw [hAeq, hb (3 * k + r), hdiv, hmod]
    push_cast; ring
  have hcos_per : ∀ (t : ℕ) (x : ℝ),
      Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (t : ℕ) (x : ℝ),
      Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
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
  have hs2 : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ (3 : ℝ) by norm_num)
    simpa [pow_two] using h
  have hterm0 : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    have e : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hs2]; norm_num
  have hterm1 : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    have e : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hs2]; norm_num
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hcosθ, hsinθ, hR]
  push_cast
  interval_cases r
  · simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, hterm0]
    ring
  · simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, hterm1]
    ring
  · simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    ring
