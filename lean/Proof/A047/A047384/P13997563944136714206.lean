import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-24+6*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047384.P13997563944136714206.correct : A047384.P13997563944136714206.Spec := by
  intro n
  have hdef0 : ∀ m : ℕ, P13997563944136714206.a m =
      (((21 * (m + 1) : ℤ) - 24 : ℝ) + 6 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hdef : ∀ m : ℕ, P13997563944136714206.a m =
      ((21 * ((m : ℝ) + 1) - 24) + 6 * Real.cos (2 * ((m : ℝ) + 1) * Real.pi / 3) +
        4 * Real.sqrt (3 : ℝ) * Real.sin (2 * ((m : ℝ) + 1) * Real.pi / 3)) / 9 := by
    intro m
    rw [hdef0 m]
    push_cast
    ring
  have hA : ∀ m : ℕ, A047384 (m + 1) = P10593190463419592005.a m := by
    intro m
    rfl
  have ha_def : ∀ m : ℕ, P10593190463419592005.a m =
      SequenceMachineLib.rec ([0, 1, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m := by
    intro m
    rfl
  have hb0 : P10593190463419592005.a 0 = 0 := by
    rw [ha_def 0]
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa using h
  have hb1 : P10593190463419592005.a 1 = 1 := by
    rw [ha_def 1]
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa using h
  have hb2 : P10593190463419592005.a 2 = 5 := by
    rw [ha_def 2]
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa using h
  have hbval3 : P10593190463419592005.a 3 = 7 := by
    rw [ha_def 3]
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa using h
  have hb_rec : ∀ m : ℕ, 4 ≤ m → P10593190463419592005.a m =
      P10593190463419592005.a (m - 1) + P10593190463419592005.a (m - 3) - P10593190463419592005.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    have e1 : m - 1 < m := by omega
    have e3 : m - 3 < m := by omega
    have e4 : m - 4 < m := by omega
    dsimp only at h
    rw [if_pos e1, if_pos e3, if_pos e4] at h
    rw [ha_def m, ha_def (m - 1), ha_def (m - 3), ha_def (m - 4)]
    exact h
  have hb3 : ∀ t : ℕ, P10593190463419592005.a (t + 3) = P10593190463419592005.a t + 7 := by
    intro t
    refine Nat.strong_induction_on t ?_
    intro s ih
    by_cases hs : s = 0
    · subst hs
      simp [hbval3, hb0]
    · have hr := hb_rec (s + 3) (by omega)
      have e1 : s + 3 - 1 = s + 2 := by omega
      have e2 : s + 3 - 3 = s := by omega
      have e3 : s + 3 - 4 = s - 1 := by omega
      rw [e1, e2, e3] at hr
      have ih' := ih (s - 1) (by omega)
      have e4 : s - 1 + 3 = s + 2 := by omega
      rw [e4] at ih'
      omega
  have hbkr : ∀ k r : ℕ, r < 3 → P10593190463419592005.a (3 * k + r) = P10593190463419592005.a r + 7 * (k : ℤ) := by
    intro k r hr
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 3 * (k + 1) + r = (3 * k + r) + 3 := by ring
      rw [e, hb3 (3 * k + r), ih]
      push_cast
      ring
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
    rw [e, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have hs3 : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrtterm0 : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    have e : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hs3]
    norm_num
  have hsqrtterm1 : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    have e : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -2 * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hs3]
    norm_num
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hA (3 * k + r), hbkr k r hr, hcosθ, hsinθ]
  push_cast
  interval_cases r
  · simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, hsqrtterm0, hb0]
    push_cast
    ring
  · simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, hsqrtterm1, hb1]
    push_cast
    ring
  · simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi, hb2]
    push_cast
    ring
