import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-9-2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047290.P9607937723654633081.correct : A047290.P9607937723654633081.Spec := by
  intro n
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hss : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht_pos : 2 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 := by
    have e : 2 * Real.sqrt 3 * (Real.sqrt 3 / 2) = Real.sqrt 3 * Real.sqrt 3 := by ring
    rw [e, hss]
  have ht_neg : 2 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -3 := by
    have e : 2 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [e, hss]
  have key : ∀ n, ((P11639142767701479755.a n : ℤ) : ℝ) =
      (((21 * (n + 1) : ℤ) - 9 : ℝ) - 2 * Real.sqrt (3 : ℝ) *
        Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have hg : P11639142767701479755.a 0 = 1 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
            simpa [P11639142767701479755.a] using h
          have hs : Real.sin ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
            have e : ((2 * ((0 : ℕ) + 1) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 := by
              push_cast
              ring
            rw [e, hsin23]
          rw [hg, hs, ht_pos]
          push_cast
          norm_num
        · have hg : P11639142767701479755.a 1 = 4 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
            simpa [P11639142767701479755.a] using h
          have hs : Real.sin ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
            have e : ((2 * ((1 : ℕ) + 1) : ℝ) * Real.pi / 3) = 4 * Real.pi / 3 := by
              push_cast
              ring
            rw [e, hsin43]
          rw [hg, hs, ht_neg]
          push_cast
          norm_num
        · have hg : P11639142767701479755.a 2 = 6 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
            simpa [P11639142767701479755.a] using h
          have hs : Real.sin ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3) = 0 := by
            have e : ((2 * ((2 : ℕ) + 1) : ℝ) * Real.pi / 3) = 2 * Real.pi := by
              push_cast
              ring
            rw [e, Real.sin_two_pi]
          rw [hg, hs]
          push_cast
          norm_num
        · have hg : P11639142767701479755.a 3 = 8 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 4, 6, 8] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
            simpa [P11639142767701479755.a] using h
          have hs : Real.sin ((2 * ((3 : ℕ) + 1) : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
            have e : ((2 * ((3 : ℕ) + 1) : ℝ) * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi := by
              push_cast
              ring
            rw [e, Real.sin_add_two_pi, hsin23]
          rw [hg, hs, ht_pos]
          push_cast
          norm_num
      · obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
        have hg : P11639142767701479755.a (t + 4) =
            P11639142767701479755.a (t + 3) + P11639142767701479755.a (t + 1) -
              P11639142767701479755.a t := by
          have h := SequenceMachineLib.rec_of_le ([1, 4, 6, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := t + 4) (by
              have hlen : ([1, 4, 6, 8] : List ℤ).length = 4 := rfl
              omega)
          have e1 : t + 4 - 1 = t + 3 := by omega
          have e2 : t + 4 - 3 = t + 1 := by omega
          have e3 : t + 4 - 4 = t := by omega
          simp only [P11639142767701479755.a]
          rw [h]
          simp [e1, e2, e3]
        have hs1 : Real.sin (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
              (2 * (((t : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        have hs2 : Real.sin (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
            Real.sin (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
          have e : (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) =
              (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_two_pi]
        rw [hg]
        simp only [Int.cast_add, Int.cast_sub]
        rw [ih (t + 3) (by omega), ih (t + 1) (by omega), ih t (by omega), hs1, hs2]
        push_cast
        ring
  have hA : A047290 (n + 1) = P11639142767701479755.a n := by
    simp [A047290]
  rw [hA, key n]
  simp only [P9607937723654633081.a, SequenceMachineLib.memo_apply]
