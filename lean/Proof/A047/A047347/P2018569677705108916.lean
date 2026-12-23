import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*(n+1)/3-3+4*sin(2*(n+1)*π/3)/(3*sqrt(3))` -/
theorem A047347.P2018569677705108916.correct : A047347.P2018569677705108916.Spec := by
  intro n
  have hb0 : P7840429224213069562.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa using h
  have hb1 : P7840429224213069562.a 1 = 1 := by
    show SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 1
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa using h
  have hb2 : P7840429224213069562.a 2 = 4 := by
    show SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 4
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa using h
  have hb3 : P7840429224213069562.a 3 = 7 := by
    show SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 7
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa using h
  have hrec : ∀ k : ℕ, 4 ≤ k → P7840429224213069562.a k =
      P7840429224213069562.a (k - 1) + P7840429224213069562.a (k - 3) -
        P7840429224213069562.a (k - 4) := by
    intro k hk
    show SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
      SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 1) +
      SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 3) -
      SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 4)
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hk)]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hb4 : P7840429224213069562.a 4 = 8 := by
    rw [hrec 4 (by norm_num)]
    norm_num [hb0, hb1, hb3]
  have hb5 : P7840429224213069562.a 5 = 11 := by
    rw [hrec 5 (by norm_num)]
    norm_num [hb1, hb2, hb4]
  have hpair : ∀ m : ℕ,
      (P7840429224213069562.a (3 * m) = 7 * (m : ℤ) ∧
        P7840429224213069562.a (3 * m + 1) = 7 * (m : ℤ) + 1 ∧
        P7840429224213069562.a (3 * m + 2) = 7 * (m : ℤ) + 4) ∧
      (P7840429224213069562.a (3 * (m + 1)) = 7 * ((m + 1 : ℕ) : ℤ) ∧
        P7840429224213069562.a (3 * (m + 1) + 1) = 7 * ((m + 1 : ℕ) : ℤ) + 1 ∧
        P7840429224213069562.a (3 * (m + 1) + 2) = 7 * ((m + 1 : ℕ) : ℤ) + 4) := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · convert hb0 using 1 <;> omega
      · convert hb1 using 1 <;> omega
      · convert hb2 using 1 <;> omega
      · convert hb3 using 1 <;> omega
      · convert hb4 using 1 <;> omega
      · convert hb5 using 1 <;> omega
    | succ m ih =>
      obtain ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩ := ih
      have c3 : P7840429224213069562.a (3 * m + 3) = 7 * (m : ℤ) + 7 := by
        convert h3 using 1 <;> omega
      have c4 : P7840429224213069562.a (3 * m + 4) = 7 * (m : ℤ) + 8 := by
        convert h4 using 1 <;> omega
      have c5 : P7840429224213069562.a (3 * m + 5) = 7 * (m : ℤ) + 11 := by
        convert h5 using 1 <;> omega
      have d0 : P7840429224213069562.a (3 * m + 6) = 7 * (m : ℤ) + 14 := by
        rw [hrec (3 * m + 6) (by omega),
          show 3 * m + 6 - 1 = 3 * m + 5 by omega,
          show 3 * m + 6 - 3 = 3 * m + 3 by omega,
          show 3 * m + 6 - 4 = 3 * m + 2 by omega, c5, c3, h2]
        ring
      have d1 : P7840429224213069562.a (3 * m + 7) = 7 * (m : ℤ) + 15 := by
        rw [hrec (3 * m + 7) (by omega),
          show 3 * m + 7 - 1 = 3 * m + 6 by omega,
          show 3 * m + 7 - 3 = 3 * m + 4 by omega,
          show 3 * m + 7 - 4 = 3 * m + 3 by omega, d0, c4, c3]
        ring
      have d2 : P7840429224213069562.a (3 * m + 8) = 7 * (m : ℤ) + 18 := by
        rw [hrec (3 * m + 8) (by omega),
          show 3 * m + 8 - 1 = 3 * m + 7 by omega,
          show 3 * m + 8 - 3 = 3 * m + 5 by omega,
          show 3 * m + 8 - 4 = 3 * m + 4 by omega, d1, c5, c4]
        ring
      refine ⟨⟨h3, h4, h5⟩, ⟨?_, ?_, ?_⟩⟩
      · convert d0 using 1 <;> omega
      · convert d1 using 1 <;> omega
      · convert d2 using 1 <;> omega
  have hAeq : ∀ k : ℕ, A047347 (k + 1) = P7840429224213069562.a k := by
    intro k
    rfl
  have hs_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs_ne : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk : 4 * (Real.sqrt 3 / 2) / (3 * Real.sqrt 3) = 2 / 3 := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hs_ne)]
    ring
  have hkneg : 4 * (-(Real.sqrt 3 / 2)) / (3 * Real.sqrt 3) = -(2 / 3) := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hs_ne)]
    ring
  have hsin_per : ∀ (k : ℕ) (x : ℝ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi, ih x]
      ring
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsinpi : Real.sin (Real.pi / 3 + Real.pi) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_add_pi, Real.sin_pi_div_three]
  have hsin0 : ∀ m : ℕ, Real.sin ((2 * (((3 * m : ℕ) : ℝ) + 1)) * Real.pi / 3) =
      Real.sqrt 3 / 2 := by
    intro m
    have e : (2 * (((3 * m : ℕ) : ℝ) + 1)) * Real.pi / 3 =
        (2 * Real.pi / 3) + (m : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per m (2 * Real.pi / 3), hsin23]
  have hsin1 : ∀ m : ℕ, Real.sin ((2 * (((3 * m + 1 : ℕ) : ℝ) + 1)) * Real.pi / 3) =
      -(Real.sqrt 3 / 2) := by
    intro m
    have e : (2 * (((3 * m + 1 : ℕ) : ℝ) + 1)) * Real.pi / 3 =
        (Real.pi / 3 + Real.pi) + (m : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per m (Real.pi / 3 + Real.pi), hsinpi]
  have hsin2 : ∀ m : ℕ, Real.sin ((2 * (((3 * m + 2 : ℕ) : ℝ) + 1)) * Real.pi / 3) = 0 := by
    intro m
    have e : (2 * (((3 * m + 2 : ℕ) : ℝ) + 1)) * Real.pi / 3 =
        (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per m (2 * Real.pi), Real.sin_two_pi]
  have hcase : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcase with h | h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3 * m := ⟨n / 3, by omega⟩
    subst hm
    have hbval := (hpair m).1.1
    rw [hAeq (3 * m), hbval]
    simp only [A047347.P2018569677705108916.a, SequenceMachineLib.memo_apply]
    rw [hsin0 m, hk]
    push_cast
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    subst hm
    have hbval := (hpair m).1.2.1
    rw [hAeq (3 * m + 1), hbval]
    simp only [A047347.P2018569677705108916.a, SequenceMachineLib.memo_apply]
    rw [hsin1 m, hkneg]
    push_cast
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    subst hm
    have hbval := (hpair m).1.2.2
    rw [hAeq (3 * m + 2), hbval]
    simp only [A047347.P2018569677705108916.a, SequenceMachineLib.memo_apply]
    rw [hsin2 m]
    simp only [mul_zero, zero_div, add_zero]
    push_cast
    ring
