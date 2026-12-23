import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+x^2+5x^3)/(1-x-x^3+x^4))` -/
theorem A047354.P17596573102972749788.correct : A047354.P17596573102972749788.Spec := by
  show ∀ n, P17596573102972749788.a n = A047354 (n + 1)
  have ha : ∀ k : ℕ, P17596573102972749788.a k =
      SequenceMachineLib.ogf [0, 1, 1, 5] [1, -1, 0, -1, 1] k := by
    intro k
    simp [P17596573102972749788.a]
  have hb : ∀ k : ℕ, A047354.P2490861339891534541.a k =
      (((21 * ((k : ℝ) + 1) - 33) - 12 * Real.cos (2 * ((k : ℝ) + 1) * Real.pi / 3) +
        4 * Real.sqrt 3 * Real.sin (2 * ((k : ℝ) + 1) * Real.pi / 3)) / 9) := by
    intro k
    simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hB : ∀ n : ℕ, A047354.P2490861339891534541.a n =
      7 * (((n / 3 : ℕ)) : ℝ) + (((n % 3 : ℕ)) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · rw [hb 0]
          have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = Real.pi - Real.pi / 3 := by
            push_cast
            ring
          have hc : Real.cos (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = -(1 / 2 : ℝ) := by
            rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
          have hs : Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
            rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
          have hsqrt : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
            have h : Real.sqrt 3 * Real.sqrt 3 = 3 :=
              Real.mul_self_sqrt (by norm_num)
            have e2 : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) =
                2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
            rw [e2, h]
            norm_num
          rw [hc, hs, hsqrt]
          norm_num
        · rw [hb 1]
          have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = Real.pi / 3 + Real.pi := by
            push_cast
            ring
          have hc : Real.cos (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -(1 / 2 : ℝ) := by
            rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
          have hs : Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
              -(Real.sqrt 3 / 2) := by
            rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
          have hsqrt : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
            have h : Real.sqrt 3 * Real.sqrt 3 = 3 :=
              Real.mul_self_sqrt (by norm_num)
            have e2 : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
                -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
            rw [e2, h]
            norm_num
          rw [hc, hs, hsqrt]
          norm_num
        · rw [hb 2]
          have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
            push_cast
            ring
          have hc : Real.cos (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 1 := by
            rw [e]
            exact Real.cos_two_pi
          have hs : Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
            rw [e]
            exact Real.sin_two_pi
          rw [hc, hs]
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
        have ih' := ih m (by omega)
        rw [hb m] at ih'
        rw [hb (m + 3)]
        have hcos : Real.cos (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.cos (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi]
        have hsin : Real.sin (2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        rw [hcos, hsin]
        have e1 : (m + 3) / 3 = m / 3 + 1 := by omega
        have e2 : (m + 3) % 3 = m % 3 := by omega
        have erhs : 7 * ((((m + 3) / 3 : ℕ)) : ℝ) + ((((m + 3) % 3 : ℕ)) : ℝ) =
            (7 * (((m / 3 : ℕ)) : ℝ) + (((m % 3 : ℕ)) : ℝ)) + 7 := by
          rw [e1, e2]
          push_cast
          ring
        rw [erhs, ← ih']
        push_cast
        ring
  have hform : ∀ n : ℕ, A047354 (n + 1) =
      7 * (((n / 3 : ℕ)) : ℤ) + (((n % 3 : ℕ)) : ℤ) := by
    intro n
    have hA : A047354 (n + 1) =
        SequenceMachineLib.roundAway (A047354.P2490861339891534541.a n) := by
      simp [A047354]
    rw [hA, hB n]
    have hcast : 7 * (((n / 3 : ℕ)) : ℝ) + (((n % 3 : ℕ)) : ℝ) =
        (((7 * (n / 3) + n % 3 : ℕ)) : ℝ) := by
      push_cast
      ring
    have hrhs : (7 * (((n / 3 : ℕ)) : ℤ) + (((n % 3 : ℕ)) : ℤ)) =
        (((7 * (n / 3) + n % 3 : ℕ)) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, hrhs]
    simp only [SequenceMachineLib.roundAway]
    rw [if_pos (Nat.cast_nonneg _), Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;>
        simp only [← ha] <;>
        simp [Finset.sum_range_succ, List.getD, ih, hform]
    · have hL : P17596573102972749788.a n =
          P17596573102972749788.a (n - 1) + P17596573102972749788.a (n - 3) -
            P17596573102972749788.a (n - 4) := by
        rw [ha n, SequenceMachineLib.ogf_eq_lags [0, 1, 1, 5] [1, -1, 0, -1, 1] n
          (by show 4 ≤ n; omega) (by show 5 ≤ n + 1; omega)]
        simp only [← ha]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      rw [hL, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega),
        hform n, hform (n - 1), hform (n - 3), hform (n - 4)]
      omega
