import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(15*(n+1)-6-3*cos(2*(n+1)*π/3)-sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047206.P3840684497501261362.correct : A047206.P3840684497501261362.Spec := by
  intro n
  have hB0 : A047206.P5264832210253127635.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    unfold A047206.P5264832210253127635.a
    exact h
  have hB1 : A047206.P5264832210253127635.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    unfold A047206.P5264832210253127635.a
    exact h
  have hB2 : A047206.P5264832210253127635.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    unfold A047206.P5264832210253127635.a
    exact h
  have hB3 : A047206.P5264832210253127635.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    unfold A047206.P5264832210253127635.a
    exact h
  have hstep : ∀ m : ℕ, 4 ≤ m →
      A047206.P5264832210253127635.a m =
        A047206.P5264832210253127635.a (m - 1) +
        A047206.P5264832210253127635.a (m - 3) -
        A047206.P5264832210253127635.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    unfold A047206.P5264832210253127635.a
    rw [h]
    have c1 : m - 1 < m := by omega
    have c3 : m - 3 < m := by omega
    have c4 : m - 4 < m := by omega
    simp [c1, c3, c4]
  have hb : ∀ m : ℕ, A047206.P5264832210253127635.a m =
      (((5 * m + 4) / 3 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hB0]
          norm_num
        · rw [hB1]
          norm_num
        · rw [hB2]
          norm_num
        · rw [hB3]
          norm_num
      · have hm4 : 4 ≤ m := by omega
        obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ m = 3 * k + r := by
          refine ⟨m / 3, m % 3, Nat.mod_lt m (by norm_num), ?_⟩
          have h := Nat.mod_add_div m 3
          omega
        rw [hstep (3 * k + r) hm4, ih (3 * k + r - 1) (by omega),
          ih (3 * k + r - 3) (by omega), ih (3 * k + r - 4) (by omega)]
        interval_cases r
        · rw [show (5 * (3 * k + 0) + 4) / 3 = 5 * k + 1 by omega,
            show (5 * (3 * k + 0 - 1) + 4) / 3 = 5 * k - 1 by omega,
            show (5 * (3 * k + 0 - 3) + 4) / 3 = 5 * k - 4 by omega,
            show (5 * (3 * k + 0 - 4) + 4) / 3 = 5 * k - 6 by omega]
          omega
        · rw [show (5 * (3 * k + 1) + 4) / 3 = 5 * k + 3 by omega,
            show (5 * (3 * k + 1 - 1) + 4) / 3 = 5 * k + 1 by omega,
            show (5 * (3 * k + 1 - 3) + 4) / 3 = 5 * k - 2 by omega,
            show (5 * (3 * k + 1 - 4) + 4) / 3 = 5 * k - 4 by omega]
          omega
        · rw [show (5 * (3 * k + 2) + 4) / 3 = 5 * k + 4 by omega,
            show (5 * (3 * k + 2 - 1) + 4) / 3 = 5 * k + 3 by omega,
            show (5 * (3 * k + 2 - 3) + 4) / 3 = 5 * k - 1 by omega,
            show (5 * (3 * k + 2 - 4) + 4) / 3 = 5 * k - 2 by omega]
          omega
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hdef : ∀ m : ℕ, P3840684497501261362.a m =
      ((((15 * (m + 1) : ℤ) - 6 : ℝ) -
        3 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) -
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9) := by
    intro m
    rfl
  have hA : A047206 (3 * k + r + 1) =
      A047206.P5264832210253127635.a (3 * k + r) := rfl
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
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hsterm : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, hss]
  have hsterm_neg : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, hss]
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * ((r : ℝ) + 1) * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        2 * ((r : ℝ) + 1) * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hA, hb (3 * k + r), hcosθ, hsinθ]
  interval_cases r
  · rw [show (5 * (3 * k + 0) + 4) / 3 = 5 * k + 1 by omega]
    simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, hsterm]
    push_cast
    ring
  · rw [show (5 * (3 * k + 1) + 4) / 3 = 5 * k + 3 by omega]
    simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, hsterm_neg]
    push_cast
    ring
  · rw [show (5 * (3 * k + 2) + 4) / 3 = 5 * k + 4 by omega]
    simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring
