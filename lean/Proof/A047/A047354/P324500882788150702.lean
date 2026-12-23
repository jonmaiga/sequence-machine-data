import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-3)` with `a(0)=0, a(1)=1, a(2)=2` -/
theorem A047354.P324500882788150702.correct : A047354.P324500882788150702.Spec := by
  unfold P324500882788150702.Spec
  intro n
  have hb : ∀ m : ℕ, P324500882788150702.a m = 7 * (m / 3) + m % 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 3
      · interval_cases m <;> simp [P324500882788150702.a, SequenceMachineLib.rec_of_lt]
      · have hm3 : 3 ≤ m := by omega
        have hle : ([0, 1, 2] : List ℕ).length ≤ m := hm3
        have hrec : P324500882788150702.a m = 7 + P324500882788150702.a (m - 3) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2] : List ℕ) (fun n a => 7 + a (n - 3)) hle
          have hlt : m - 3 < m := by omega
          simpa [P324500882788150702.a, hlt] using h
        rw [hrec, IH (m - 3) (by omega)]
        have hdiv : (m - 3) / 3 = m / 3 - 1 := by omega
        have hmod : (m - 3) % 3 = m % 3 := by omega
        have hpos : 1 ≤ m / 3 := by omega
        rw [hdiv, hmod]
        omega
  have cos_shift : ∀ (k : ℕ) (x : ℝ), Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp
    | succ k IH =>
      intro x
      have e : x + ((k : ℝ) + 1) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      push_cast
      rw [e, Real.cos_add_two_pi, IH x]
  have sin_shift : ∀ (k : ℕ) (x : ℝ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp
    | succ k IH =>
      intro x
      have e : x + ((k : ℝ) + 1) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      push_cast
      rw [e, Real.sin_add_two_pi, IH x]
  have hn : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) := by
    have h : n = 3 * (n / 3) + n % 3 := by omega
    exact_mod_cast h
  have hc : P2490861339891534541.a n = ((7 * (n / 3) + n % 3 : ℕ) : ℝ) := by
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      omega
    simp only [P2490861339891534541.a, SequenceMachineLib.memo_apply]
    push_cast
    rcases hr with hr | hr | hr
    · have hA : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + ((n / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [hn, hr]
        push_cast
        ring
      have hcos : Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
        rw [hA, cos_shift]
        have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      have hsin : Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [hA, sin_shift]
        have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hss : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
        have e : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
        rw [e, h3]
        norm_num
      rw [hcos, hsin, hss, hn, hr]
      push_cast
      ring
    · have hA : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 + ((n / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [hn, hr]
        push_cast
        ring
      have hcos : Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
        rw [hA, cos_shift]
        have e : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
        rw [e, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
        ring
      have hsin : Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        rw [hA, sin_shift]
        have e : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
        rw [e, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
        ring
      have hss : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
        have e : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
        rw [e, h3]
        norm_num
      rw [hcos, hsin, hss, hn, hr]
      push_cast
      ring
    · have hA : 2 * ((n : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi + ((n / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [hn, hr]
        push_cast
        ring
      have hcos : Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) = 1 := by
        rw [hA, cos_shift, Real.cos_two_pi]
      have hsin : Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) = 0 := by
        rw [hA, sin_shift, Real.sin_two_pi]
      rw [hcos, hsin, hn, hr]
      push_cast
      ring
  have hround : A047354 (n + 1) = ((7 * (n / 3) + n % 3 : ℕ) : ℤ) := by
    have h1 : A047354 (n + 1) = SequenceMachineLib.roundAway (P2490861339891534541.a n) := by
      unfold A047354
      rw [Nat.add_sub_cancel]
    rw [h1, hc]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    apply Int.floor_eq_iff.mpr
    constructor <;> simp only [Int.cast_natCast] <;> linarith
  rw [hb n]
  exact hround.symm
