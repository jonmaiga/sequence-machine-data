import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(15*(n+1)-12+3*cos(2*(n+1)*π/3)-sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047212.P6221684334796372711.correct : A047212.P6221684334796372711.Spec := by
  intro n
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hss : Real.sqrt (3 : ℝ) * Real.sqrt (3 : ℝ) = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have htpos : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
    calc Real.sqrt 3 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 2 := by ring
      _ = 3 / 2 := by rw [hss]
  have htneg : Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -3 / 2 := by
    calc Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -((Real.sqrt 3 * Real.sqrt 3) / 2) := by ring
      _ = -3 / 2 := by
        rw [hss]
        norm_num
  have hb0 : A047212.P2417433116165128359.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047212.P2417433116165128359.a] using h
  have hb1 : A047212.P2417433116165128359.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047212.P2417433116165128359.a] using h
  have hb2 : A047212.P2417433116165128359.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047212.P2417433116165128359.a] using h
  have hb3 : A047212.P2417433116165128359.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047212.P2417433116165128359.a] using h
  have hrec : ∀ n : ℕ, 4 ≤ n →
      A047212.P2417433116165128359.a n =
        A047212.P2417433116165128359.a (n - 1) +
          A047212.P2417433116165128359.a (n - 3) -
          A047212.P2417433116165128359.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simp only [A047212.P2417433116165128359.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have key : ∀ n : ℕ,
      (((15 * (n + 1) : ℤ) - 12 : ℝ) + 3 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) -
        Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9 =
      ((A047212.P2417433116165128359.a n : ℤ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos23, hsin23, hb0, htpos]
          push_cast
          norm_num
        · have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by
            push_cast
            ring
          rw [e, hcos43, hsin43, hb1, htneg]
          push_cast
          norm_num
        · have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_two_pi, Real.sin_two_pi, hb2]
          push_cast
          norm_num
        · have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
              2 * Real.pi / 3 + 2 * Real.pi := by
            push_cast
            ring
          rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos23, hsin23, hb3, htpos]
          push_cast
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih_m := ih m (by omega)
        have ih_m1 := ih (m + 1) (by omega)
        have ih_m3 := ih (m + 3) (by omega)
        have hrec' := hrec (m + 4) (by omega)
        have e1 : m + 4 - 1 = m + 3 := by omega
        have e2 : m + 4 - 3 = m + 1 := by omega
        have e3 : m + 4 - 4 = m := by omega
        rw [e1, e2, e3] at hrec'
        have ep4 : 2 * (((m + 4 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        have ep3 : 2 * (((m + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
            2 * (((m : ℕ) : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
          push_cast
          ring
        rw [hrec', ep4, Real.cos_add_two_pi, Real.sin_add_two_pi]
        push_cast
        rw [← ih_m3, ← ih_m1, ← ih_m, ep3, Real.cos_add_two_pi, Real.sin_add_two_pi]
        push_cast
        ring
  simpa [P6221684334796372711.a, A047212] using key n
