import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-9-9*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047378.P7874992076443356243.correct : A047378.P7874992076443356243.Spec := by
  have hb0 : A047378.P13086821730108616353.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simp only [A047378.P13086821730108616353.a]
    simpa using h
  have hb1 : A047378.P13086821730108616353.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simp only [A047378.P13086821730108616353.a]
    simpa using h
  have hb2 : A047378.P13086821730108616353.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simp only [A047378.P13086821730108616353.a]
    simpa using h
  have hb3 : A047378.P13086821730108616353.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simp only [A047378.P13086821730108616353.a]
    simpa using h
  have hrec : ∀ n : ℕ, 4 ≤ n → A047378.P13086821730108616353.a n = A047378.P13086821730108616353.a (n - 1) + A047378.P13086821730108616353.a (n - 3) - A047378.P13086821730108616353.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([2, 4, 5, 9] : List ℤ).length ≤ n by simpa using hn)
    simp only [A047378.P13086821730108616353.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hB3 : ∀ n : ℕ, 3 * A047378.P13086821730108616353.a n = 7 * (n : ℤ) + (if n % 3 = 0 then 6 else if n % 3 = 1 then 5 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · norm_num [hb0]
        · norm_num [hb1]
        · norm_num [hb2]
        · norm_num [hb3]
      · push_neg at hn
        rw [hrec n hn]
        have h1 := ih (n - 1) (by omega)
        have h3 := ih (n - 3) (by omega)
        have h4 := ih (n - 4) (by omega)
        have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
          have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
          omega
        have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [c1] at h1
        rw [c3] at h3
        rw [c4] at h4
        rcases hr with hr | hr | hr
        · have m1 : (n - 1) % 3 = 2 := by omega
          have m3 : (n - 3) % 3 = 0 := by omega
          have m4 : (n - 4) % 3 = 2 := by omega
          rw [m1, if_neg (show ¬((2 : ℕ) = 0) by norm_num), if_neg (show ¬((2 : ℕ) = 1) by norm_num)] at h1
          rw [m3, if_pos rfl] at h3
          rw [m4, if_neg (show ¬((2 : ℕ) = 0) by norm_num), if_neg (show ¬((2 : ℕ) = 1) by norm_num)] at h4
          rw [hr, if_pos rfl]
          linarith
        · have m1 : (n - 1) % 3 = 0 := by omega
          have m3 : (n - 3) % 3 = 1 := by omega
          have m4 : (n - 4) % 3 = 0 := by omega
          rw [m1, if_pos rfl] at h1
          rw [m3, if_neg (show ¬((1 : ℕ) = 0) by norm_num), if_pos rfl] at h3
          rw [m4, if_pos rfl] at h4
          rw [hr, if_neg (show ¬((1 : ℕ) = 0) by norm_num), if_pos rfl]
          linarith
        · have m1 : (n - 1) % 3 = 1 := by omega
          have m3 : (n - 3) % 3 = 2 := by omega
          have m4 : (n - 4) % 3 = 1 := by omega
          rw [m1, if_neg (show ¬((1 : ℕ) = 0) by norm_num), if_pos rfl] at h1
          rw [m3, if_neg (show ¬((2 : ℕ) = 0) by norm_num), if_neg (show ¬((2 : ℕ) = 1) by norm_num)] at h3
          rw [m4, if_neg (show ¬((1 : ℕ) = 0) by norm_num), if_pos rfl] at h4
          rw [hr, if_neg (show ¬((2 : ℕ) = 0) by norm_num), if_neg (show ¬((2 : ℕ) = 1) by norm_num)]
          linarith
  have hA : ∀ n : ℕ, A047378 (n + 1) = A047378.P13086821730108616353.a n := by
    intro n
    simp [A047378]
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hdef : ∀ m : ℕ, P7874992076443356243.a m = (((21 * (m + 1) : ℤ) - 9 : ℝ) - 9 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) + Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hcos_per : ∀ (t : ℕ) (x : ℝ), Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) = (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (t : ℕ) (x : ℝ), Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) = (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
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
  have hsqrt_mul : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 := Real.mul_self_sqrt (by norm_num)
  have hst1 : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, hsqrt_mul]
  have hst2 : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, hsqrt_mul]
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 = (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 = (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hA (3 * k + r), hcosθ, hsinθ]
  push_cast
  interval_cases r
  · simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, hst1]
    have h3 := hB3 (3 * k + 0)
    have hmod0 : (3 * k + 0) % 3 = 0 := by omega
    rw [hmod0, if_pos rfl] at h3
    have h3R : (3 : ℝ) * (A047378.P13086821730108616353.a (3 * k + 0) : ℝ) = 7 * (3 * (k : ℝ) + 0) + 6 := by exact_mod_cast h3
    have hBval : (A047378.P13086821730108616353.a (3 * k + 0) : ℝ) = 7 * (k : ℝ) + 2 := by linarith
    rw [hBval]
    ring
  · simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, hst2]
    have h3 := hB3 (3 * k + 1)
    have hmod1 : (3 * k + 1) % 3 = 1 := by omega
    rw [hmod1, if_neg (show ¬((1 : ℕ) = 0) by norm_num), if_pos rfl] at h3
    have h3R : (3 : ℝ) * (A047378.P13086821730108616353.a (3 * k + 1) : ℝ) = 7 * (3 * (k : ℝ) + 1) + 5 := by exact_mod_cast h3
    have hBval : (A047378.P13086821730108616353.a (3 * k + 1) : ℝ) = 7 * (k : ℝ) + 4 := by linarith
    rw [hBval]
    ring
  · simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    have h3 := hB3 (3 * k + 2)
    have hmod2 : (3 * k + 2) % 3 = 2 := by omega
    rw [hmod2, if_neg (show ¬((2 : ℕ) = 0) by norm_num), if_neg (show ¬((2 : ℕ) = 1) by norm_num)] at h3
    have h3R : (3 : ℝ) * (A047378.P13086821730108616353.a (3 * k + 2) : ℝ) = 7 * (3 * (k : ℝ) + 2) + 1 := by exact_mod_cast h3
    have hBval : (A047378.P13086821730108616353.a (3 * k + 2) : ℝ) = 7 * (k : ℝ) + 5 := by linarith
    rw [hBval]
    ring
