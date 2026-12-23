import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7` -/
theorem A047354.P14388772833069298714.correct : A047354.P14388772833069298714.Spec := by
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hper_cos : ∀ (t : ℕ) (x : ℝ),
      Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ k ih =>
        push_cast
        rw [show x + ((k : ℝ) + 1) * (2 * Real.pi)
            = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, ih]
  have hper_sin : ∀ (t : ℕ) (x : ℝ),
      Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ k ih =>
        push_cast
        rw [show x + ((k : ℝ) + 1) * (2 * Real.pi)
            = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [h, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    simp
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have h : (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [h, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
    simp
  have hterm23 : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = (6 : ℝ) := by
    calc 4 * Real.sqrt 3 * (Real.sqrt 3 / 2)
        = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 6 := by rw [hsqrt]; norm_num
  have hterm43 : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = (-6 : ℝ) := by
    calc 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2))
        = -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      _ = -6 := by rw [hsqrt]; norm_num
  have hround : ∀ k : ℤ, SequenceMachineLib.roundAway (k : ℝ) = k := by
    intro k
    unfold SequenceMachineLib.roundAway
    by_cases hk : (0 : ℝ) ≤ (k : ℝ)
    · rw [if_pos hk, Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    · rw [if_neg hk]
      have hf : ⌊-(k : ℝ) + 1 / 2⌋ = -k := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hf, neg_neg]
  have hA : ∀ n, A047354 (n + 1)
      = 7 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by
    intro n
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r : ℕ, r < 3 ∧ n = 3 * t + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
    interval_cases r
    · have hdiv : (3 * t + 0) / 3 = t := by omega
      have hmod : (3 * t + 0) % 3 = 0 := by omega
      rw [hdiv, hmod]
      simp only [Nat.cast_zero, add_zero]
      rw [← hround (7 * (t : ℤ))]
      unfold A047354
      simp only [Nat.add_sub_cancel, P2490861339891534541.a,
        SequenceMachineLib.memo_apply]
      congr 1
      push_cast
      have hθ : 2 * (3 * (t : ℝ) + 1) * Real.pi / 3
          = 2 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by ring
      rw [hθ, hper_cos, hper_sin, hcos23, hsin23, hterm23]
      push_cast
      ring
    · have hdiv : (3 * t + 1) / 3 = t := by omega
      have hmod : (3 * t + 1) % 3 = 1 := by omega
      rw [hdiv, hmod]
      simp only [Nat.cast_one]
      rw [← hround (7 * (t : ℤ) + 1)]
      unfold A047354
      simp only [Nat.add_sub_cancel, P2490861339891534541.a,
        SequenceMachineLib.memo_apply]
      congr 1
      push_cast
      have hθ : 2 * ((3 * (t : ℝ) + 1) + 1) * Real.pi / 3
          = 4 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by ring
      rw [hθ, hper_cos, hper_sin, hcos43, hsin43, hterm43]
      push_cast
      ring
    · have hdiv : (3 * t + 2) / 3 = t := by omega
      have hmod : (3 * t + 2) % 3 = 2 := by omega
      rw [hdiv, hmod]
      push_cast
      rw [← hround (7 * (t : ℤ) + 2)]
      unfold A047354
      simp only [Nat.add_sub_cancel, P2490861339891534541.a,
        SequenceMachineLib.memo_apply]
      congr 1
      push_cast
      have hθ : 2 * ((3 * (t : ℝ) + 2) + 1) * Real.pi / 3
          = 0 + ((t + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [hθ, hper_cos, hper_sin, Real.cos_zero, Real.sin_zero]
      push_cast
      ring
  have ha : ∀ n, P14388772833069298714.a n
      = 7 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases h4 : 4 ≤ n
        · have hrec : P14388772833069298714.a n
              = P14388772833069298714.a (n - 1)
                + P14388772833069298714.a (n - 3)
                - P14388772833069298714.a (n - 4) := by
            have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n)
              (by simpa using h4)
            simpa [P14388772833069298714.a, show n - 1 < n by omega,
              show n - 3 < n by omega, show n - 4 < n by omega] using h
          rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega),
            ih (n - 4) (by omega)]
          omega
        · have hn4 : n < 4 := by omega
          interval_cases n
          · simpa [P14388772833069298714.a] using
              SequenceMachineLib.rec_of_lt ([0, 1, 2, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0)
                (by decide)
          · simpa [P14388772833069298714.a] using
              SequenceMachineLib.rec_of_lt ([0, 1, 2, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1)
                (by decide)
          · simpa [P14388772833069298714.a] using
              SequenceMachineLib.rec_of_lt ([0, 1, 2, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2)
                (by decide)
          · simpa [P14388772833069298714.a] using
              SequenceMachineLib.rec_of_lt ([0, 1, 2, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3)
                (by decide)
  intro n
  rw [ha n, hA n]
