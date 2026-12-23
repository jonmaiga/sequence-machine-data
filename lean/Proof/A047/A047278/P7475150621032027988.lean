import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[xor(1, n%3)]+n` -/
theorem A047278.P7475150621032027988.correct : A047278.P7475150621032027988.Spec := by
  intro n
  have hf0 : ∀ k : ℕ, k % 3 = 0 → P7475150621032027988.f1 k = 1 := by
    intro k hk
    have e : P7475150621032027988.f1 k = Nat.xor 1 (k % 3) := by
      simp only [P7475150621032027988.f1, SequenceMachineLib.memo_apply]
    rw [e, hk]; decide
  have hf1 : ∀ k : ℕ, k % 3 = 1 → P7475150621032027988.f1 k = 0 := by
    intro k hk
    have e : P7475150621032027988.f1 k = Nat.xor 1 (k % 3) := by
      simp only [P7475150621032027988.f1, SequenceMachineLib.memo_apply]
    rw [e, hk]; decide
  have hf2 : ∀ k : ℕ, k % 3 = 2 → P7475150621032027988.f1 k = 3 := by
    intro k hk
    have e : P7475150621032027988.f1 k = Nat.xor 1 (k % 3) := by
      simp only [P7475150621032027988.f1, SequenceMachineLib.memo_apply]
    rw [e, hk]; decide
  have ha_succ : ∀ n : ℕ, P7475150621032027988.a (n + 1) =
      P7475150621032027988.a n + P7475150621032027988.f1 (n + 1) + 1 := by
    intro n
    simp only [P7475150621032027988.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have ha0 : P7475150621032027988.a 0 = 1 := by
    first
      | decide
      | rfl
      | simp [P7475150621032027988.a, P7475150621032027988.f1]
  have ha1 : P7475150621032027988.a 1 = 2 := by
    have h := ha_succ 0
    rw [ha0, hf1 1 (by decide)] at h
    exact h
  have ha2 : P7475150621032027988.a 2 = 6 := by
    have h := ha_succ 1
    rw [ha1, hf2 2 (by decide)] at h
    exact h
  have ha3 : ∀ q : ℕ, P7475150621032027988.a (3 * q) = 7 * q + 1 ∧
      P7475150621032027988.a (3 * q + 1) = 7 * q + 2 ∧
      P7475150621032027988.a (3 * q + 2) = 7 * q + 6 := by
    intro q
    induction q with
    | zero => exact ⟨ha0, ha1, ha2⟩
    | succ q ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have hA : P7475150621032027988.a (3 * (q + 1)) = 7 * (q + 1) + 1 := by
        rw [show 3 * (q + 1) = (3 * q + 2) + 1 by ring, ha_succ, h2,
          hf0 ((3 * q + 2) + 1) (by omega)] <;> ring
      have hB : P7475150621032027988.a (3 * (q + 1) + 1) = 7 * (q + 1) + 2 := by
        rw [show 3 * (q + 1) + 1 = (3 * (q + 1)) + 1 by ring, ha_succ, hA,
          hf1 (3 * (q + 1) + 1) (by omega)] <;> ring
      have hC : P7475150621032027988.a (3 * (q + 1) + 2) = 7 * (q + 1) + 6 := by
        rw [show 3 * (q + 1) + 2 = (3 * (q + 1) + 1) + 1 by ring, ha_succ, hB,
          hf2 ((3 * (q + 1) + 1) + 1) (by omega)] <;> ring
      exact ⟨hA, hB, hC⟩
  have hcos_per : ∀ (q : ℕ) (x : ℝ),
      Real.cos (x + (q : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro q x
    induction q with
    | zero => simp
    | succ q ih =>
      push_cast
      rw [show x + ((q : ℝ) + 1) * (2 * Real.pi) =
        (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (q : ℕ) (x : ℝ),
      Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro q x
    induction q with
    | zero => simp
    | succ q ih =>
      push_cast
      rw [show x + ((q : ℝ) + 1) * (2 * Real.pi) =
        (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, ih]
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three] <;> ring
  have hsin4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three,
      Real.cos_pi_div_three] <;> ring
  have hroundNat : ∀ k : ℕ,
      SequenceMachineLib.roundAway (k : ℝ) = (k : ℤ) := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (Nat.cast_nonneg k), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hval0 : ∀ q : ℕ, P9168122148482022948.a (3 * q) =
      ((7 * q + 1 : ℕ) : ℝ) := by
    intro q
    have hsqrt : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num)
    have hang : (2 * (((3 * q : ℕ) : ℝ) + 1) * Real.pi / 3) =
        2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
    rw [hang, hcos_per, hsin_per, hcos2, hsin2]
    push_cast
    linear_combination (2 / 9 : ℝ) * hsqrt
  have hval1 : ∀ q : ℕ, P9168122148482022948.a (3 * q + 1) =
      ((7 * q + 2 : ℕ) : ℝ) := by
    intro q
    have hsqrt : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num)
    have hang : (2 * (((3 * q + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        4 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
    rw [hang, hcos_per, hsin_per, hcos4, hsin4]
    push_cast
    linear_combination (-2 / 9 : ℝ) * hsqrt
  have hval2 : ∀ q : ℕ, P9168122148482022948.a (3 * q + 2) =
      ((7 * q + 6 : ℕ) : ℝ) := by
    intro q
    have hang : (2 * (((3 * q + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
    rw [hang, hcos_per, hsin_per]
    simp only [Real.cos_zero, Real.sin_zero]
    push_cast
    ring
  have hR0 : ∀ q : ℕ, A047278 (3 * q + 1) =
      ((7 * q + 1 : ℕ) : ℤ) := by
    intro q
    show SequenceMachineLib.roundAway
      (P9168122148482022948.a (3 * q + 1 - 1)) = ((7 * q + 1 : ℕ) : ℤ)
    rw [show 3 * q + 1 - 1 = 3 * q by omega, hval0 q, hroundNat]
  have hR1 : ∀ q : ℕ, A047278 (3 * q + 1 + 1) =
      ((7 * q + 2 : ℕ) : ℤ) := by
    intro q
    show SequenceMachineLib.roundAway
      (P9168122148482022948.a (3 * q + 1 + 1 - 1)) = ((7 * q + 2 : ℕ) : ℤ)
    rw [show 3 * q + 1 + 1 - 1 = 3 * q + 1 by omega, hval1 q, hroundNat]
  have hR2 : ∀ q : ℕ, A047278 (3 * q + 2 + 1) =
      ((7 * q + 6 : ℕ) : ℤ) := by
    intro q
    show SequenceMachineLib.roundAway
      (P9168122148482022948.a (3 * q + 2 + 1 - 1)) = ((7 * q + 6 : ℕ) : ℤ)
    rw [show 3 * q + 2 + 1 - 1 = 3 * q + 2 by omega, hval2 q, hroundNat]
  obtain ⟨q, r, hn, hr⟩ : ∃ q r, n = 3 * q + r ∧ r < 3 :=
    ⟨n / 3, n % 3, by omega, by omega⟩
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · rw [hn]
    simp only [add_zero]
    rw [(ha3 q).1, hR0 q]
  · rw [hn, (ha3 q).2.1, hR1 q]
  · rw [hn, (ha3 q).2.2, hR2 q]
