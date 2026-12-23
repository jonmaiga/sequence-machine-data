import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A168056(n)+A130481(n)` -/
theorem A047278.P16982036794965048293.correct : A047278.P16982036794965048293.Spec := by
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have hnat : 3 * (m / 3) + m % 3 = m := by omega
    have hmQ : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      exact_mod_cast hnat.symm
    have hmodQ : ((m % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt m (by norm_num)
    have hmodnonneg : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) := by positivity
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have h130 : ∀ n : ℕ, A130481 n = (((n + 1) / 3 : ℕ) : ℤ) + (((2 * (n + 1)) / 3 : ℕ) : ℤ) := by
    intro n
    have e1 : ((n : ℚ) + 1) = (((n + 1 : ℕ)) : ℚ) := by push_cast; ring
    have e2 : (2 * ((n : ℚ) + 1)) = (((2 * (n + 1) : ℕ)) : ℚ) := by push_cast; ring
    simp only [A130481, A130481.P9696471928252359888.a, SequenceMachineLib.memo_apply]
    rw [e2, e1, hfloor (n + 1), hfloor (2 * (n + 1))]
  have h168 : ∀ n : ℕ, A168056 n = (if n % 3 = 2 then 4 * ((n / 3 : ℕ) : ℤ) + 3 else 4 * ((n / 3 : ℕ) : ℤ) + 1) := by
    have ha0 : SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] 0 = 1 := by
      rw [SequenceMachineLib.ogf_zero]
      decide
    have ha1 : SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] 1 = 1 := by
      rw [SequenceMachineLib.ogf_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [ha0]
      decide
    have ha2 : SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] 2 = 3 := by
      rw [SequenceMachineLib.ogf_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [ha0, ha1]
      decide
    have ha3 : SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] 3 = 5 := by
      rw [SequenceMachineLib.ogf_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [ha0, ha1, ha2]
      decide
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      simp only [A168056, A168056.P14054458995204772042.a, SequenceMachineLib.memo_apply]
      simp only [A168056, A168056.P14054458995204772042.a, SequenceMachineLib.memo_apply] at ih
      by_cases hn : n < 4
      · interval_cases n
        · rw [ha0]; norm_num
        · rw [ha1]; norm_num
        · rw [ha2]; norm_num
        · rw [ha3]; norm_num
      · have hn4 : 4 ≤ n := by omega
        have hlag := SequenceMachineLib.ogf_eq_lags [1, 0, 2, 1] [1, -1, 0, -1, 1] n
          (by show 4 ≤ n; omega) (by show 5 ≤ n + 1; omega)
        have hrec : SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] n =
            SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] (n - 1) +
            SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] (n - 3) -
            SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, -1, 1] (n - 4) := by
          rw [hlag]
          simp [Finset.sum_range_succ, List.getD] <;> ring
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        split_ifs <;> omega
  have hcos_add : ∀ (x : ℝ) (q : ℕ), Real.cos (x + (q : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro x q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_add : ∀ (x : ℝ) (q : ℕ), Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [e, Real.sin_add_two_pi, ih]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt1 : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    calc 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 6 := by rw [hs3]; norm_num
  have hsqrt2 : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    calc 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      _ = -6 := by rw [hs3]; norm_num
  have hRHS : ∀ n : ℕ, A047278 (n + 1) =
      (if n % 3 = 2 then 7 * ((n / 3 : ℕ) : ℤ) + 6
       else if n % 3 = 1 then 7 * ((n / 3 : ℕ) : ℤ) + 2
       else 7 * ((n / 3 : ℕ) : ℤ) + 1) := by
    intro n
    simp only [A047278, A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
    rw [show n + 1 - 1 = n by omega]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q := ⟨n / 3, by omega⟩
      rw [show (3 * q) % 3 = 0 by omega, show (3 * q) / 3 = q by omega,
        if_neg (show ¬ ((0 : ℕ) = 2) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1) by norm_num)]
      push_cast
      rw [show 2 * (3 * (q : ℝ) + 1) * Real.pi / 3 =
            2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) by ring,
        hcos_add, hsin_add,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, hsqrt1,
        show ((21 * (3 * (q : ℝ) + 1) - 15) + 6 * (-(1 / 2)) + 6) / 9 =
          ((7 * (q : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring]
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      constructor <;> linarith
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
      rw [show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 1) / 3 = q by omega,
        if_neg (show ¬ ((1 : ℕ) = 2) by norm_num), if_pos (show (1 : ℕ) = 1 by norm_num)]
      push_cast
      rw [show 2 * (3 * (q : ℝ) + 1 + 1) * Real.pi / 3 =
            Real.pi / 3 + Real.pi + (q : ℝ) * (2 * Real.pi) by ring,
        hcos_add, hsin_add, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three, hsqrt2,
        show ((21 * (3 * (q : ℝ) + 1 + 1) - 15) + 6 * (-(1 / 2)) + (-6)) / 9 =
          ((7 * (q : ℤ) + 2 : ℤ) : ℝ) by push_cast; ring]
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      constructor <;> linarith
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
      rw [show (3 * q + 2) % 3 = 2 by omega, show (3 * q + 2) / 3 = q by omega,
        if_pos (show (2 : ℕ) = 2 by norm_num)]
      push_cast
      have hangle : 2 * (3 * (q : ℝ) + 2 + 1) * Real.pi / 3 =
          0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hangle, hcos_add, hsin_add, Real.cos_zero, Real.sin_zero,
        show ((21 * (3 * (q : ℝ) + 2 + 1) - 15) + 6 * 1 + 4 * Real.sqrt 3 * 0) / 9 =
          ((7 * (q : ℤ) + 6 : ℤ) : ℝ) by push_cast; ring]
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      constructor <;> linarith
  intro n
  simp only [P16982036794965048293.a, SequenceMachineLib.memo_apply]
  rw [h168 n, h130 n, hRHS n]
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hd1 : (n + 1) / 3 = n / 3 := by omega
    have hd2 : 2 * (n + 1) / 3 = 2 * (n / 3) := by omega
    rw [hd1, hd2]
    split_ifs <;> push_cast <;> omega
  · have hd1 : (n + 1) / 3 = n / 3 := by omega
    have hd2 : 2 * (n + 1) / 3 = 2 * (n / 3) + 1 := by omega
    rw [hd1, hd2]
    split_ifs <;> push_cast <;> omega
  · have hd1 : (n + 1) / 3 = n / 3 + 1 := by omega
    have hd2 : 2 * (n + 1) / 3 = 2 * (n / 3) + 2 := by omega
    rw [hd1, hd2]
    split_ifs <;> push_cast <;> omega
