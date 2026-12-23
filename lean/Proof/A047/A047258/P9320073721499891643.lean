import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-1-2*sin(2*(n+1)*π/3)/sqrt(3)` -/
theorem A047258.P9320073721499891643.correct : A047258.P9320073721499891643.Spec := by
  intro n
  have hB0 : A047258.P9073791806533743364.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)]
    rfl
  have hB1 : A047258.P9073791806533743364.a 1 = 4 := by
    show SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)]
    rfl
  have hB2 : A047258.P9073791806533743364.a 2 = 5 := by
    show SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)]
    rfl
  have hB3 : A047258.P9073791806533743364.a 3 = 6 := by
    show SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 6
    rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)]
    rfl
  have hrec : ∀ k : ℕ, 4 ≤ k →
      A047258.P9073791806533743364.a k =
        A047258.P9073791806533743364.a (k - 1) +
        A047258.P9073791806533743364.a (k - 3) -
        A047258.P9073791806533743364.a (k - 4) := by
    intro k hk
    show SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
      SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 1) +
      SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 3) -
      SequenceMachineLib.rec ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 4)
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hk)]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hB : ∀ k : ℕ, A047258.P9073791806533743364.a k =
      2 * (k : ℤ) + (((2 * (k % 3)) % 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hkcases with rfl | rfl | rfl | rfl
        · rw [hB0]; norm_num
        · rw [hB1]; norm_num
        · rw [hB2]; norm_num
        · rw [hB3]; norm_num
      · have hk4 : 4 ≤ k := by omega
        rw [hrec k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
        have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
          have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
          omega
        rcases hc with h | h | h <;> omega
  have hA : ∀ n : ℕ, A047258 (n + 1) =
      A047258.P9073791806533743364.a n := by
    intro n
    rfl
  have hdef : ∀ k : ℕ, A047258.P9320073721499891643.a k =
      ((2 * (k + 1) : ℤ) - 1 : ℝ) -
        2 * Real.sin ((2 * (k + 1) : ℝ) * Real.pi / 3) / Real.sqrt (3 : ℝ) := by
    intro k
    rfl
  have hs_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs_ne : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk1 : (2 : ℝ) * (Real.sqrt 3 / 2) / Real.sqrt 3 = 1 := by
    have e : (2 : ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 := by ring
    rw [e, div_self hs_ne]
  have hk2 : (2 : ℝ) * (-(Real.sqrt 3 / 2)) / Real.sqrt 3 = -1 := by
    have e : (2 : ℝ) * (-(Real.sqrt 3 / 2)) / Real.sqrt 3 =
        -((2 : ℝ) * (Real.sqrt 3 / 2) / Real.sqrt 3) := by ring
    rw [e, hk1]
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
  have hsinc0 : ∀ m : ℕ, Real.sin (2 * (3 * (m : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
    intro m
    have e : 2 * (3 * (m : ℝ) + 1) * Real.pi / 3 =
        (2 * Real.pi / 3) + (m : ℝ) * (2 * Real.pi) := by ring
    rw [e, hsin_per m (2 * Real.pi / 3), hsin23]
  have hsinc1 : ∀ m : ℕ, Real.sin (2 * (3 * (m : ℝ) + 1 + 1) * Real.pi / 3) =
      -(Real.sqrt 3 / 2) := by
    intro m
    have e : 2 * (3 * (m : ℝ) + 1 + 1) * Real.pi / 3 =
        (Real.pi / 3 + Real.pi) + (m : ℝ) * (2 * Real.pi) := by ring
    rw [e, hsin_per m (Real.pi / 3 + Real.pi), hsinpi]
  have hsinc2 : ∀ m : ℕ, Real.sin (2 * (3 * (m : ℝ) + 2 + 1) * Real.pi / 3) = 0 := by
    intro m
    have e : 2 * (3 * (m : ℝ) + 2 + 1) * Real.pi / 3 =
        (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) := by ring
    rw [e, hsin_per m (2 * Real.pi), Real.sin_two_pi]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hcase : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcase with h | h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3 * m := ⟨n / 3, by omega⟩
    subst hm
    have hmod : (3 * m) % 3 = 0 := by omega
    have hmodcast : (((2 * ((3 * m) % 3)) % 3 : ℕ) : ℤ) = 0 := by norm_num [hmod]
    rw [hdef (3 * m), hA (3 * m), hB (3 * m), hmodcast]
    push_cast
    rw [hsinc0 m, hk1]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    subst hm
    have hmod : (3 * m + 1) % 3 = 1 := by omega
    have hmodcast : (((2 * ((3 * m + 1) % 3)) % 3 : ℕ) : ℤ) = 2 := by norm_num [hmod]
    rw [hdef (3 * m + 1), hA (3 * m + 1), hB (3 * m + 1), hmodcast]
    push_cast
    rw [hsinc1 m, hk2]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    subst hm
    have hmod : (3 * m + 2) % 3 = 2 := by omega
    have hmodcast : (((2 * ((3 * m + 2) % 3)) % 3 : ℕ) : ℤ) = 1 := by norm_num [hmod]
    rw [hdef (3 * m + 2), hA (3 * m + 2), hB (3 * m + 2), hmodcast]
    push_cast
    rw [hsinc2 m]
    ring
