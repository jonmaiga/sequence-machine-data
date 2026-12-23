import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(12*(n+1)-12+3*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047395.P2772010815844272560.correct : A047395.P2772010815844272560.Spec := by
  have hb0 : P2627764212287270210.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    have h' : SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0 := by
      simpa using h
    exact h'
  have hb1 : P2627764212287270210.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    have h' : SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2 := by
      simpa using h
    exact h'
  have hb2 : P2627764212287270210.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    have h' : SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 6 := by
      simpa using h
    exact h'
  have hb3 : P2627764212287270210.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    have h' : SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 8 := by
      simpa using h
    exact h'
  have hrec : ∀ m : ℕ, 4 ≤ m → P2627764212287270210.a m =
      P2627764212287270210.a (m - 1) + P2627764212287270210.a (m - 3) -
        P2627764212287270210.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    have h2 : SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m =
      SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 1) +
      SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 3) -
      SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 4) := by
      simpa [h1, h3, h4] using h
    exact h2
  have hB : ∀ m : ℕ, P2627764212287270210.a m =
      8 * ((m / 3 : ℕ) : ℤ) +
        (if m % 3 = 0 then 0 else if m % 3 = 1 then 2 else 6) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        rw [hrec m hm4, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
        have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
          have hlt := Nat.mod_lt m (by norm_num : 0 < 3)
          omega
        rcases hr with hr | hr | hr
        · have a1 : (m - 1) % 3 = 2 := by omega
          have a2 : (m - 3) % 3 = 0 := by omega
          have a3 : (m - 4) % 3 = 2 := by omega
          simp [hr, a1, a2, a3]
          omega
        · have a1 : (m - 1) % 3 = 0 := by omega
          have a2 : (m - 3) % 3 = 1 := by omega
          have a3 : (m - 4) % 3 = 0 := by omega
          simp [hr, a1, a2, a3]
          omega
        · have a1 : (m - 1) % 3 = 1 := by omega
          have a2 : (m - 3) % 3 = 2 := by omega
          have a3 : (m - 4) % 3 = 1 := by omega
          simp [hr, a1, a2, a3]
          omega
  have hdef : ∀ m : ℕ, P2772010815844272560.a m =
      2 * (((12 * (m + 1) : ℤ) - 12 : ℝ) + 3 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) +
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hA : ∀ m : ℕ, A047395 (m + 1) = P2627764212287270210.a m := by
    intro m
    rfl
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
  have hsq : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, hsq]
  have hsqrt_neg : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, hsq]
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hdiv : (3 * k + r) / 3 = k := by omega
  have hmod : (3 * k + r) % 3 = r := by omega
  rw [hdef (3 * k + r), hA (3 * k + r), hB (3 * k + r), hdiv, hmod]
  have eang : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
      (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [eang, hcos_per k, hsin_per k]
  interval_cases r
  · simp only [Nat.cast_zero]
    have eang0 : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang0, hcos23, hsin23, hsqrt_pos]
    push_cast <;> simp <;> ring
  · simp only [Nat.cast_one]
    have eang1 : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang1, hcos43, hsin43, hsqrt_neg]
    push_cast <;> simp <;> ring
  · simp only [Nat.cast_ofNat]
    have eang2 : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang2, Real.cos_two_pi, Real.sin_two_pi]
    push_cast <;> simp <;> ring
