import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(24*(n+1)-21+3*cos(2*(n+1)*π/3)+5*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047396.P14880321769505121781.correct : A047396.P14880321769505121781.Spec := by
  intro n
  have hdef : ∀ m : ℕ, P14880321769505121781.a m =
      (((24 * (m + 1) : ℤ) - 21 : ℝ) + 3 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) + 5 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hb0 : P3219746775049119401.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hb1 : P3219746775049119401.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hb2 : P3219746775049119401.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hb3 : P3219746775049119401.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hb_rec : ∀ t : ℕ, P3219746775049119401.a (t + 4) =
      P3219746775049119401.a (t + 3) + P3219746775049119401.a (t + 1) -
        P3219746775049119401.a t := by
    intro t
    have hle : ([1, 2, 6, 9] : List ℤ).length ≤ t + 4 := by
      show 4 ≤ t + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := t + 4) hle
    have e1 : t + 4 - 1 = t + 3 := by omega
    have e2 : t + 4 - 3 = t + 1 := by omega
    have e3 : t + 4 - 4 = t := by omega
    have h1 : t + 3 < t + 4 := by omega
    have h2 : t + 1 < t + 4 := by omega
    have h3 : t < t + 4 := by omega
    simp only [e1, e2, e3] at h
    simp [h1, h2, h3] at h
    exact h
  have hcos23 : Real.cos (2 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt (3 : ℝ) / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt (3 : ℝ) / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have ht_pos : 5 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 15 / 2 := by
    have e : 5 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (5 / 2) * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) := by ring
    rw [e, hss]
    norm_num
  have ht_neg : 5 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(15 / 2 : ℝ) := by
    have e : 5 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((5 / 2) * (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ))) := by ring
    rw [e, hss]
    norm_num
  have hmain : ∀ n : ℕ, P14880321769505121781.a n =
      (P3219746775049119401.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hdef 0, hb0]
          simp only [Nat.cast_zero]
          have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
          rw [eang, hcos23, hsin23, ht_pos]
          push_cast
          ring
        · rw [hdef 1, hb1]
          simp only [Nat.cast_one]
          have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
          rw [eang, hcos43, hsin43, ht_neg]
          push_cast
          ring
        · rw [hdef 2, hb2]
          simp only [Nat.cast_ofNat]
          have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
          rw [eang, Real.cos_two_pi, Real.sin_two_pi]
          push_cast
          ring
        · rw [hdef 3, hb3]
          simp only [Nat.cast_ofNat]
          have eang : 2 * ((3 : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by ring
          rw [eang, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, ht_pos]
          push_cast
          ring
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 4 := ⟨n - 4, by omega⟩
        rw [hb_rec t]
        push_cast
        rw [← ih (t + 3) (by omega), ← ih (t + 1) (by omega), ← ih t (by omega),
          hdef (t + 4), hdef (t + 3), hdef (t + 1), hdef t]
        have hcos_a : Real.cos (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have hsin_a : Real.sin (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        have hcos_b : Real.cos (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have hsin_b : Real.sin (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        rw [hcos_a, hsin_a, hcos_b, hsin_b]
        push_cast
        ring
  have hA : A047396 (n + 1) = P3219746775049119401.a n := by
    show P3219746775049119401.a ((n + 1) - 1) = P3219746775049119401.a n
    rw [Nat.add_sub_cancel]
  rw [hA]
  exact hmain n
