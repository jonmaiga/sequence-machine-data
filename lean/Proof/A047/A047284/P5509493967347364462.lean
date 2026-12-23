import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-9+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047284.P5509493967347364462.correct : A047284.P5509493967347364462.Spec := by
  intro n
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hterm_pos : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    calc 4 * Real.sqrt 3 * (Real.sqrt 3 / 2)
        = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 2 * 3 := by rw [hsqrt]
      _ = 6 := by norm_num
  have hterm_neg : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    calc 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2))
        = -2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = -2 * 3 := by rw [hsqrt]
      _ = -6 := by norm_num
  have hsin_period : ∀ (x : ℝ) (k : ℕ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show x + ((k : ℝ) + 1) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, Real.sin_add_two_pi, ih]
  have hb0 : P9390719853575627462.a 0 = 2 := by
    have hrec := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simp [P9390719853575627462.a, hrec]
  have hb1 : P9390719853575627462.a 1 = 3 := by
    have hrec := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simp [P9390719853575627462.a, hrec]
  have hb2 : P9390719853575627462.a 2 = 6 := by
    have hrec := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simp [P9390719853575627462.a, hrec]
  have hb3 : P9390719853575627462.a 3 = 9 := by
    have hrec := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simp [P9390719853575627462.a, hrec]
  have hb_step : ∀ t : ℕ, P9390719853575627462.a (t + 4) = P9390719853575627462.a (t + 3) + P9390719853575627462.a (t + 1) - P9390719853575627462.a t := by
    intro t
    have hlen : ([2, 3, 6, 9] : List ℤ).length ≤ t + 4 := by
      rw [show ([2, 3, 6, 9] : List ℤ).length = 4 from rfl]
      omega
    have hrec := SequenceMachineLib.rec_of_le ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [P9390719853575627462.a]
    rw [hrec]
    have e1 : t + 4 - 1 = t + 3 := by omega
    have e2 : t + 4 - 3 = t + 1 := by omega
    have e3 : t + 4 - 4 = t := by omega
    have h1 : t + 3 < t + 4 := by omega
    have h2 : t + 1 < t + 4 := by omega
    have h3 : t < t + 4 := by omega
    simp [e1, e2, e3, h1, h2, h3]
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 4
    · interval_cases n
      · have hs : Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
          have e : (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = 2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hsin23]
        simp only [P5509493967347364462.a, A047284, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
        rw [hb0, hs, hterm_pos]
        push_cast <;> norm_num
      · have hs : Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          have e : (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = (-(2 * Real.pi / 3) + (((1 : ℕ) : ℝ) * (2 * Real.pi))) := by
            push_cast
            ring
          rw [e, hsin_period, Real.sin_neg, hsin23]
        simp only [P5509493967347364462.a, A047284, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
        rw [hb1, hs, hterm_neg]
        push_cast <;> norm_num
      · have hs : Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
          have e : (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = (0 + (((1 : ℕ) : ℝ) * (2 * Real.pi))) := by
            push_cast
            ring
          rw [e, hsin_period, Real.sin_zero]
        simp only [P5509493967347364462.a, A047284, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
        rw [hb2, hs]
        push_cast <;> norm_num
      · have hs : Real.sin (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
          have e : (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3) = (2 * Real.pi / 3 + (((1 : ℕ) : ℝ) * (2 * Real.pi))) := by
            push_cast
            ring
          rw [e, hsin_period, hsin23]
        simp only [P5509493967347364462.a, A047284, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
        rw [hb3, hs, hterm_pos]
        push_cast <;> norm_num
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
      have IH3 : P5509493967347364462.a (t + 3) = (P9390719853575627462.a (t + 3) : ℝ) := by
        have h := IH (t + 3) (by omega)
        simpa only [A047284, Nat.add_sub_cancel] using h
      have IH1 : P5509493967347364462.a (t + 1) = (P9390719853575627462.a (t + 1) : ℝ) := by
        have h := IH (t + 1) (by omega)
        simpa only [A047284, Nat.add_sub_cancel] using h
      have IH0 : P5509493967347364462.a t = (P9390719853575627462.a t : ℝ) := by
        have h := IH t (by omega)
        simpa only [A047284, Nat.add_sub_cancel] using h
      have hs1 : Real.sin (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sin (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) := by
        have e : (2 * (((t + 4 : ℕ) : ℝ) + 1) * Real.pi / 3) = (2 * (((t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + (((1 : ℕ) : ℝ) * (2 * Real.pi))) := by
          push_cast
          ring
        rw [e, hsin_period]
      have hs2 : Real.sin (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sin (2 * ((t : ℝ) + 1) * Real.pi / 3) := by
        have e : (2 * (((t + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) = (2 * ((t : ℝ) + 1) * Real.pi / 3 + (((1 : ℕ) : ℝ) * (2 * Real.pi))) := by
          push_cast
          ring
        rw [e, hsin_period]
      have hb := hb_step t
      simp only [A047284, Nat.add_sub_cancel]
      rw [hb]
      push_cast
      rw [← IH3, ← IH1, ← IH0]
      simp only [P5509493967347364462.a, SequenceMachineLib.memo_apply]
      rw [hs1, hs2]
      push_cast <;> ring
