import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-5+2*cos(2*(n+1)*π/3))/3` -/
theorem A047267.P17918824089236723126.correct : A047267.P17918824089236723126.Spec := by
  intro n
  have hA : ∀ m : ℕ, P17918824089236723126.a m =
      (((6 * (m + 1) : ℤ) - 5 : ℝ) +
        2 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 3 := fun m => rfl
  have hR : ∀ m : ℕ, A047267 (m + 1) =
      A047267.P9445888636316524669.a m := fun m => rfl
  have hb0 : A047267.P9445888636316524669.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 0 < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa using h
  have hb1 : A047267.P9445888636316524669.a 1 = 2 := by
    show SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 1 < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa using h
  have hb2 : A047267.P9445888636316524669.a 2 = 5 := by
    show SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 2 < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa using h
  have hb3 : A047267.P9445888636316524669.a 3 = 6 := by
    show SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 6
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 3 < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa using h
  have hrec : ∀ k : ℕ,
      A047267.P9445888636316524669.a (k + 4) =
        A047267.P9445888636316524669.a (k + 3) +
          A047267.P9445888636316524669.a (k + 1) -
            A047267.P9445888636316524669.a k := by
    intro k
    show SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 4) =
      SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 3) +
      SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 1) -
      SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 4 ≤ k + 4 by omega)
    have h1 : k + 3 < k + 4 := by omega
    have h2 : k + 1 < k + 4 := by omega
    have h3 : k < k + 4 := by omega
    simp only [show k + 4 - 1 = k + 3 by omega,
      show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega,
      if_pos h1, if_pos h2, if_pos h3] at h
    exact h
  have key : ∀ m : ℕ,
      (6 * ((m : ℝ) + 1) - 5 +
        2 * Real.cos (2 * ((m : ℝ) + 1) * Real.pi / 3)) / 3 =
        (A047267.P9445888636316524669.a m : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m IH =>
      by_cases hm : m < 4
      · interval_cases m
        · have hc : Real.cos (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
            have e : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3 =
                Real.pi - Real.pi / 3 := by
              push_cast
              ring
            rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
            norm_num
          rw [hb0]
          linear_combination (2 / 3 : ℝ) * hc
        · have hc : Real.cos (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
            have e : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
                Real.pi / 3 + Real.pi := by
              push_cast
              ring
            rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
            norm_num
          rw [hb1]
          linear_combination (2 / 3 : ℝ) * hc
        · have hc : Real.cos (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 1 := by
            have e : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by
              push_cast
              ring
            rw [e, Real.cos_two_pi]
          rw [hb2]
          linear_combination (2 / 3 : ℝ) * hc
        · have hc : Real.cos (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
            have e : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
                (Real.pi - Real.pi / 3) + 2 * Real.pi := by
              push_cast
              ring
            rw [e, Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
            norm_num
          rw [hb3]
          linear_combination (2 / 3 : ℝ) * hc
      · push_neg at hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
        have IH3 := IH (k + 3) (by omega)
        have IH1 := IH (k + 1) (by omega)
        have IH0 := IH k (by omega)
        have hrecR : (A047267.P9445888636316524669.a (k + 4) : ℝ) =
            (A047267.P9445888636316524669.a (k + 3) : ℝ) +
              (A047267.P9445888636316524669.a (k + 1) : ℝ) -
                (A047267.P9445888636316524669.a k : ℝ) := by
          rw [hrec k]
          push_cast
          ring
        rw [hrecR]
        have hcA : Real.cos (2 * ((k : ℝ) + 5) * Real.pi / 3) =
            Real.cos (2 * ((k : ℝ) + 2) * Real.pi / 3) := by
          have e : 2 * ((k : ℝ) + 5) * Real.pi / 3 =
              2 * ((k : ℝ) + 2) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.cos_add_two_pi]
        have hcB : Real.cos (2 * ((k : ℝ) + 4) * Real.pi / 3) =
            Real.cos (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
          have e : 2 * ((k : ℝ) + 4) * Real.pi / 3 =
              2 * ((k : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.cos_add_two_pi]
        have hadd5 : ∀ x : ℝ, x + 4 + 1 = x + 5 := fun x => by ring
        have hadd4 : ∀ x : ℝ, x + 3 + 1 = x + 4 := fun x => by ring
        have hadd2 : ∀ x : ℝ, x + 1 + 1 = x + 2 := fun x => by ring
        push_cast at IH3 IH1 IH0 ⊢
        simp only [hadd5, hadd4, hadd2] at IH3 IH1 IH0 ⊢
        linear_combination IH3 + IH1 - IH0 + (2 / 3 : ℝ) * hcA - (2 / 3 : ℝ) * hcB
  have hk := key n
  rw [hA n, hR n, ← hk]
  push_cast
  ring
