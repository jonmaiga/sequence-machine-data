import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-9-8*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047320.P17662421379972509575.correct : A047320.P17662421379972509575.Spec := by
  intro n
  have key : ∀ k : ℕ, (A047320.P2280778315708017815.a k : ℝ) =
      (((21 * (k + 1) : ℤ) - 9 : ℝ) - 8 * Real.sqrt (3 : ℝ) *
        Real.sin ((2 * (k + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · have hb : A047320.P2280778315708017815.a 0 = 0 :=
            SequenceMachineLib.rec_of_lt _ _ (by norm_num)
          rw [hb]
          have hs : Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) =
              Real.sqrt 3 / 2 := by
            have harg : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
                Real.pi - Real.pi / 3 := by
              push_cast
              ring
            rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
          rw [hs]
          push_cast
          have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 :=
            Real.mul_self_sqrt (by norm_num)
          have hprod : 8 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 12 := by
            calc 8 * Real.sqrt 3 * (Real.sqrt 3 / 2) =
                4 * (Real.sqrt 3 * Real.sqrt 3) := by ring
              _ = 12 := by rw [hsqrt]; norm_num
          linarith
        · have hb : A047320.P2280778315708017815.a 1 = 5 :=
            SequenceMachineLib.rec_of_lt _ _ (by norm_num)
          rw [hb]
          have hs : Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
              -(Real.sqrt 3 / 2) := by
            have harg : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
                Real.pi / 3 + Real.pi := by
              push_cast
              ring
            rw [harg, Real.sin_add_pi, Real.sin_pi_div_three]
          rw [hs]
          push_cast
          have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 :=
            Real.mul_self_sqrt (by norm_num)
          have hprod : 8 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -12 := by
            calc 8 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
                -(4 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
              _ = -12 := by rw [hsqrt]; norm_num
          linarith
        · have hb : A047320.P2280778315708017815.a 2 = 6 :=
            SequenceMachineLib.rec_of_lt _ _ (by norm_num)
          rw [hb]
          have hs : Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
            have harg : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
              push_cast
              ring
            rw [harg, Real.sin_two_pi]
          rw [hs]
          push_cast
          norm_num
        · have hb : A047320.P2280778315708017815.a 3 = 7 :=
            SequenceMachineLib.rec_of_lt _ _ (by norm_num)
          rw [hb]
          have hs : Real.sin (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
              Real.sqrt 3 / 2 := by
            have harg : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
                2 * Real.pi / 3 + 2 * Real.pi := by
              push_cast
              ring
            rw [harg, Real.sin_add_two_pi,
              show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
              Real.sin_pi_sub, Real.sin_pi_div_three]
          rw [hs]
          push_cast
          have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 :=
            Real.mul_self_sqrt (by norm_num)
          have hprod : 8 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 12 := by
            calc 8 * Real.sqrt 3 * (Real.sqrt 3 / 2) =
                4 * (Real.sqrt 3 * Real.sqrt 3) := by ring
              _ = 12 := by rw [hsqrt]; norm_num
          linarith
      · push_neg at hk
        have hcR1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
          have h2 : (((k - 1 + 1 : ℕ) : ℝ)) = (k : ℝ) := by
            rw [show k - 1 + 1 = k by omega]
          push_cast at h2
          linarith
        have hcR3 : (((k - 3 : ℕ) : ℝ)) = (k : ℝ) - 3 := by
          have h2 : (((k - 3 + 3 : ℕ) : ℝ)) = (k : ℝ) := by
            rw [show k - 3 + 3 = k by omega]
          push_cast at h2
          linarith
        have hcR4 : (((k - 4 : ℕ) : ℝ)) = (k : ℝ) - 4 := by
          have h2 : (((k - 4 + 4 : ℕ) : ℝ)) = (k : ℝ) := by
            rw [show k - 4 + 4 = k by omega]
          push_cast at h2
          linarith
        have hcZ1 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by
          have h2 : (((k - 1 + 1 : ℕ) : ℤ)) = (k : ℤ) := by
            rw [show k - 1 + 1 = k by omega]
          push_cast at h2
          linarith
        have hcZ3 : (((k - 3 : ℕ) : ℤ)) = (k : ℤ) - 3 := by
          have h2 : (((k - 3 + 3 : ℕ) : ℤ)) = (k : ℤ) := by
            rw [show k - 3 + 3 = k by omega]
          push_cast at h2
          linarith
        have hcZ4 : (((k - 4 : ℕ) : ℤ)) = (k : ℤ) - 4 := by
          have h2 : (((k - 4 + 4 : ℕ) : ℤ)) = (k : ℤ) := by
            rw [show k - 4 + 4 = k by omega]
          push_cast at h2
          linarith
        have hs3 : Real.sin ((2 * (((k - 3 : ℕ) : ℝ) + 1)) * Real.pi / 3) =
            Real.sin ((2 * ((k : ℝ) + 1)) * Real.pi / 3) := by
          have harg : (2 * (((k - 3 : ℕ) : ℝ) + 1)) * Real.pi / 3 =
              (2 * ((k : ℝ) + 1)) * Real.pi / 3 - 2 * Real.pi := by
            rw [hcR3]
            ring
          rw [harg, Real.sin_sub_two_pi]
        have hs4 : Real.sin ((2 * (((k - 4 : ℕ) : ℝ) + 1)) * Real.pi / 3) =
            Real.sin ((2 * (((k - 1 : ℕ) : ℝ) + 1)) * Real.pi / 3) := by
          have harg : (2 * (((k - 4 : ℕ) : ℝ) + 1)) * Real.pi / 3 =
              (2 * (((k - 1 : ℕ) : ℝ) + 1)) * Real.pi / 3 - 2 * Real.pi := by
            rw [hcR4, hcR1]
            ring
          rw [harg, Real.sin_sub_two_pi]
        have hbrec : A047320.P2280778315708017815.a k =
            A047320.P2280778315708017815.a (k - 1) +
            A047320.P2280778315708017815.a (k - 3) -
            A047320.P2280778315708017815.a (k - 4) := by
          have h : SequenceMachineLib.rec ([0, 5, 6, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k
                (fun i => if i < k then SequenceMachineLib.rec
                  ([0, 5, 6, 7] : List ℤ)
                  (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) i else 0) :=
            SequenceMachineLib.rec_of_le _ _ (by simpa using hk)
          show SequenceMachineLib.rec ([0, 5, 6, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
              SequenceMachineLib.rec ([0, 5, 6, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 1) +
              SequenceMachineLib.rec ([0, 5, 6, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 3) -
              SequenceMachineLib.rec ([0, 5, 6, 7] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 4)
          rw [h]
          simp [show k - 1 < k by omega, show k - 3 < k by omega,
            show k - 4 < k by omega]
        have hbR : (A047320.P2280778315708017815.a k : ℝ) =
            (A047320.P2280778315708017815.a (k - 1) : ℝ) +
            (A047320.P2280778315708017815.a (k - 3) : ℝ) -
            (A047320.P2280778315708017815.a (k - 4) : ℝ) := by
          exact_mod_cast hbrec
        have h1 := ih (k - 1) (by omega)
        have h3 := ih (k - 3) (by omega)
        have h4 := ih (k - 4) (by omega)
        rw [hbR, h1, h3, h4, hs3, hs4, hcZ1, hcZ3, hcZ4, hcR1]
        push_cast
        ring
  have hk := key n
  simp only [A047320.P17662421379972509575.a, A047320,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hk.symm
