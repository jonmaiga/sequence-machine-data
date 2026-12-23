import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-21+3*cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047386.P12845514542847658121.correct : A047386.P12845514542847658121.Spec := by
  have hdef : ∀ m : ℕ, P12845514542847658121.a m =
      (21 * (m : ℝ) + 3 * Real.cos (2 * ((m : ℝ) + 1) * Real.pi / 3) +
        Real.sqrt (3 : ℝ) * Real.sin (2 * ((m : ℝ) + 1) * Real.pi / 3)) / 9 := by
    intro m
    unfold P12845514542847658121.a
    rw [SequenceMachineLib.memo_apply]
    push_cast
    ring_nf
  have hA : ∀ n : ℕ, A047386 (n + 1) = P2577178386288031813.a n := by
    intro n
    unfold A047386
    rw [Nat.add_sub_cancel]
  have hb0 : P2577178386288031813.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hb1 : P2577178386288031813.a 1 = 2 := by
    show SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hb2 : P2577178386288031813.a 2 = 5 := by
    show SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hb3 : P2577178386288031813.a 3 = 7 := by
    show SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 7
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hrec : ∀ k : ℕ, P2577178386288031813.a (k + 4) =
      P2577178386288031813.a (k + 3) + P2577178386288031813.a (k + 1) -
        P2577178386288031813.a k := by
    intro k
    have hle : ([0, 2, 5, 7] : List ℤ).length ≤ k + 4 := by
      show 4 ≤ k + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
    show SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 4) =
      SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 3) +
        SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 1) -
        SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k
    rw [h]
    simp [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega, show k + 3 < k + 4 by omega,
      show k + 1 < k + 4 by omega, show k < k + 4 by omega]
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
  have hcos83 : Real.cos (8 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [e, Real.cos_add_two_pi, hcos23]
  have hsin83 : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [e, Real.sin_add_two_pi, hsin23]
  have hs2 : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 3 / 2 := by
    have hsqrt : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
      Real.mul_self_sqrt (by norm_num)
    have e : Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) =
        (Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2 := by ring
    rw [e, hsqrt]
  have hs2neg : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -(3 / 2 : ℝ) := by
    have hsqrt : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
      Real.mul_self_sqrt (by norm_num)
    have e : Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) =
        -((Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ)) / 2) := by ring
    rw [e, hsqrt]
  have hcos_add3 : ∀ k : ℕ,
      Real.cos (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.cos (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
    intro k
    have e : 2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((k : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.cos_add_two_pi]
  have hsin_add3 : ∀ k : ℕ,
      Real.sin (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sin (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
    intro k
    have e : 2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((k : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.sin_add_two_pi]
  have hcos_add4 : ∀ k : ℕ,
      Real.cos (2 * (((k + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.cos (2 * (((k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
    intro k
    have e : 2 * (((k + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * (((k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.cos_add_two_pi]
  have hsin_add4 : ∀ k : ℕ,
      Real.sin (2 * (((k + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sin (2 * (((k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
    intro k
    have e : 2 * (((k + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * (((k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, Real.sin_add_two_pi]
  have hFrec : ∀ k : ℕ, P12845514542847658121.a (k + 4) =
      P12845514542847658121.a (k + 3) + P12845514542847658121.a (k + 1) -
        P12845514542847658121.a k := by
    intro k
    rw [hdef (k + 4), hdef (k + 3), hdef (k + 1), hdef k,
      hcos_add4 k, hsin_add4 k, hcos_add3 k, hsin_add3 k]
    push_cast
    ring
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 4
  · interval_cases n
    · rw [hdef 0, hA 0, hb0]
      simp only [Nat.cast_zero, Int.cast_zero]
      have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
      rw [eang, hcos23, hsin23, hs2]
      norm_num
    · rw [hdef 1, hA 1, hb1]
      simp only [Nat.cast_one]
      have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
      rw [eang, hcos43, hsin43, hs2neg]
      norm_num
    · rw [hdef 2, hA 2, hb2]
      simp only [Nat.cast_ofNat]
      have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
      rw [eang, Real.cos_two_pi, Real.sin_two_pi]
      norm_num
    · rw [hdef 3, hA 3, hb3]
      simp only [Nat.cast_ofNat]
      have eang : 2 * ((3 : ℝ) + 1) * Real.pi / 3 = 8 * Real.pi / 3 := by ring
      rw [eang, hcos83, hsin83, hs2]
      norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have ih3 := ih (k + 3) (by omega)
    have ih1 := ih (k + 1) (by omega)
    have ih0 := ih k (by omega)
    rw [hA (k + 3)] at ih3
    rw [hA (k + 1)] at ih1
    rw [hA k] at ih0
    rw [hA (k + 4), hrec k]
    push_cast
    rw [← ih3, ← ih1, ← ih0]
    exact hFrec k
