import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-12-6*cos(2*(n+1)*π/3)-2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047376.P8459717019754079963.correct : A047376.P8459717019754079963.Spec := by
  intro n
  have hb0 : A047376.P16363263419380333710.a 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    exact h
  have hb1 : A047376.P16363263419380333710.a 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    exact h
  have hb2 : A047376.P16363263419380333710.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    exact h
  have hb3 : A047376.P16363263419380333710.a 3 = 8 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    exact h
  have hrec : ∀ n : ℕ, 4 ≤ n →
      A047376.P16363263419380333710.a n =
        A047376.P16363263419380333710.a (n - 1) +
        A047376.P16363263419380333710.a (n - 3) -
        A047376.P16363263419380333710.a (n - 4) := by
    intro n hn
    have hlen : ([1, 4, 5, 8] : List ℤ).length ≤ n := by
      have h4 : ([1, 4, 5, 8] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have e1 : n - 1 < n := by omega
    have e3 : n - 3 < n := by omega
    have e4 : n - 4 < n := by omega
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
      SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
      SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
    rw [h]
    simp [e1, e3, e4]
  have hform_bound : ∀ bound n k r : ℕ, n < bound → r < 3 → n = 3 * k + r →
      A047376.P16363263419380333710.a n =
        7 * (k : ℤ) + 1 + 4 * (r : ℤ) - (r : ℤ) ^ 2 := by
    intro bound
    induction bound with
    | zero =>
      intro n k r hb hr hn
      omega
    | succ bound ihb =>
      intro n k r hb hr hn
      subst hn
      by_cases hlt : 3 * k + r < 4
      · have hk : k ≤ 1 := by omega
        interval_cases k <;> interval_cases r <;>
          try (norm_num [hb0, hb1, hb2, hb3]) <;> omega
      · have hge : 4 ≤ 3 * k + r := by omega
        interval_cases r
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          have e1 : 3 * (k' + 2) + 0 - 1 = 3 * (k' + 1) + 2 := by omega
          have e3 : 3 * (k' + 2) + 0 - 3 = 3 * (k' + 1) + 0 := by omega
          have e4 : 3 * (k' + 2) + 0 - 4 = 3 * k' + 2 := by omega
          rw [hrec (3 * (k' + 2) + 0) (by omega), e1, e3, e4,
            ihb (3 * (k' + 1) + 2) (k' + 1) 2 (by omega) (by norm_num) rfl,
            ihb (3 * (k' + 1) + 0) (k' + 1) 0 (by omega) (by norm_num) rfl,
            ihb (3 * k' + 2) k' 2 (by omega) (by norm_num) rfl]
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 3 * (k' + 1) + 1 - 1 = 3 * (k' + 1) + 0 := by omega
          have e3 : 3 * (k' + 1) + 1 - 3 = 3 * k' + 1 := by omega
          have e4 : 3 * (k' + 1) + 1 - 4 = 3 * k' + 0 := by omega
          rw [hrec (3 * (k' + 1) + 1) (by omega), e1, e3, e4,
            ihb (3 * (k' + 1) + 0) (k' + 1) 0 (by omega) (by norm_num) rfl,
            ihb (3 * k' + 1) k' 1 (by omega) (by norm_num) rfl,
            ihb (3 * k' + 0) k' 0 (by omega) (by norm_num) rfl]
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 3 * (k' + 1) + 2 - 1 = 3 * (k' + 1) + 1 := by omega
          have e3 : 3 * (k' + 1) + 2 - 3 = 3 * k' + 2 := by omega
          have e4 : 3 * (k' + 1) + 2 - 4 = 3 * k' + 1 := by omega
          rw [hrec (3 * (k' + 1) + 2) (by omega), e1, e3, e4,
            ihb (3 * (k' + 1) + 1) (k' + 1) 1 (by omega) (by norm_num) rfl,
            ihb (3 * k' + 2) k' 2 (by omega) (by norm_num) rfl,
            ihb (3 * k' + 1) k' 1 (by omega) (by norm_num) rfl]
          push_cast
          ring
  have hform : ∀ k r : ℕ, r < 3 →
      A047376.P16363263419380333710.a (3 * k + r) =
        7 * (k : ℤ) + 1 + 4 * (r : ℤ) - (r : ℤ) ^ 2 := by
    intro k r hr
    exact hform_bound (3 * k + r + 1) (3 * k + r) k r (by omega) hr rfl
  have hA : ∀ m : ℕ, A047376 (m + 1) =
      A047376.P16363263419380333710.a m := by
    intro m
    simp [A047376]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hdef : ∀ m : ℕ, P8459717019754079963.a m =
      (((21 * (m + 1) : ℤ) - 12 : ℝ) -
        6 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) -
        2 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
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
  have hsqrt : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have ht0 : (2 : ℝ) * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 := by
    have e : (2 : ℝ) * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) := by ring
    rw [e, hsqrt]
  have ht1 : (2 : ℝ) * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -3 := by
    have e : (2 : ℝ) * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -(Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hsqrt]
  have hb := hform k r hr
  have hcosθ : Real.cos (2 * (3 * (k : ℝ) + (r : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (3 * (k : ℝ) + (r : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (3 * (k : ℝ) + (r : ℝ) + 1) * Real.pi / 3) =
      Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (3 * (k : ℝ) + (r : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r)]
  push_cast
  rw [hcosθ, hsinθ, hA, hb]
  interval_cases r
  · simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, ht0]
    push_cast
    ring
  · simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, ht1]
    push_cast
    ring
  · simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring
