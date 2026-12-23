import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[7-a(n-1)-a(n-2)]` with `a(0)=1, a(1)=1, a(2)=4` -/
theorem A047278.P7412892332757971518.correct : A047278.P7412892332757971518.Spec := by
  intro n
  have hf0 : P7412892332757971518.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1) - f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P7412892332757971518.f1] using h
  have hf1 : P7412892332757971518.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1) - f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P7412892332757971518.f1] using h
  have hf2 : P7412892332757971518.f1 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1) - f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P7412892332757971518.f1] using h
  have hf_rec : ∀ n, 3 ≤ n → P7412892332757971518.f1 n =
      7 - P7412892332757971518.f1 (n - 1) - P7412892332757971518.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 1, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1) - f1 (n - 2)) (n := n) (by exact hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P7412892332757971518.f1, h1, h2] using h
  have hf3 : P7412892332757971518.f1 3 = 2 := by
    have h := hf_rec 3 (by norm_num)
    simpa [hf1, hf2] using h
  have ha_succ : ∀ n, P7412892332757971518.a (n + 1) =
      P7412892332757971518.a n + P7412892332757971518.f1 (n + 1) := by
    intro n
    simp only [P7412892332757971518.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P7412892332757971518.a 0 = 1 := by
    simp [P7412892332757971518.a, hf0]
  have ha1 : P7412892332757971518.a 1 = 2 := by
    have h := ha_succ 0
    rw [ha0, hf1] at h
    norm_num at h
    exact h
  have ha2 : P7412892332757971518.a 2 = 6 := by
    have h := ha_succ 1
    rw [ha1, hf2] at h
    norm_num at h
    exact h
  have hblock : ∀ k, P7412892332757971518.f1 (3 * k + 1) = 1 ∧
      P7412892332757971518.f1 (3 * k + 2) = 4 ∧
      P7412892332757971518.f1 (3 * k + 3) = 2 ∧
      P7412892332757971518.a (3 * k) = 7 * (k : ℤ) + 1 ∧
      P7412892332757971518.a (3 * k + 1) = 7 * (k : ℤ) + 2 ∧
      P7412892332757971518.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [hf1, hf2, hf3, ha0, ha1, ha2]
    | succ k ih =>
      obtain ⟨ihf1, ihf2, ihf3, iha0, iha1, iha2⟩ := ih
      have hf4 : P7412892332757971518.f1 (3 * k + 4) = 1 := by
        have h := hf_rec (3 * k + 4) (by omega)
        have e1 : 3 * k + 4 - 1 = 3 * k + 3 := by omega
        have e2 : 3 * k + 4 - 2 = 3 * k + 2 := by omega
        rw [e1, e2, ihf3, ihf2] at h
        norm_num at h
        exact h
      have hf5 : P7412892332757971518.f1 (3 * k + 5) = 4 := by
        have h := hf_rec (3 * k + 5) (by omega)
        have e1 : 3 * k + 5 - 1 = 3 * k + 4 := by omega
        have e2 : 3 * k + 5 - 2 = 3 * k + 3 := by omega
        rw [e1, e2, hf4, ihf3] at h
        norm_num at h
        exact h
      have hf6 : P7412892332757971518.f1 (3 * k + 6) = 2 := by
        have h := hf_rec (3 * k + 6) (by omega)
        have e1 : 3 * k + 6 - 1 = 3 * k + 5 := by omega
        have e2 : 3 * k + 6 - 2 = 3 * k + 4 := by omega
        rw [e1, e2, hf5, hf4] at h
        norm_num at h
        exact h
      have ha3 : P7412892332757971518.a (3 * k + 3) = 7 * (k : ℤ) + 8 := by
        have h := ha_succ (3 * k + 2)
        have e : 3 * k + 2 + 1 = 3 * k + 3 := by omega
        rw [e, iha2, ihf3] at h
        omega
      have ha4 : P7412892332757971518.a (3 * k + 4) = 7 * (k : ℤ) + 9 := by
        have h := ha_succ (3 * k + 3)
        have e : 3 * k + 3 + 1 = 3 * k + 4 := by omega
        rw [e, ha3, hf4] at h
        omega
      have ha5 : P7412892332757971518.a (3 * k + 5) = 7 * (k : ℤ) + 13 := by
        have h := ha_succ (3 * k + 4)
        have e : 3 * k + 4 + 1 = 3 * k + 5 := by omega
        rw [e, ha4, hf5] at h
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
        rw [e]; exact hf4
      · have e : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
        rw [e]; exact hf5
      · have e : 3 * (k + 1) + 3 = 3 * k + 6 := by ring
        rw [e]; exact hf6
      · have e : 3 * (k + 1) = 3 * k + 3 := by ring
        rw [e, ha3]; push_cast; ring
      · have e : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
        rw [e, ha4]; push_cast; ring
      · have e : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
        rw [e, ha5]; push_cast; ring
  have hcos_per : ∀ (x : ℝ) (k : ℕ),
      Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [heq, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (x : ℝ) (k : ℕ),
      Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [heq, Real.sin_add_two_pi, ih]
  have hround : ∀ m : ℤ, 0 ≤ m → SequenceMachineLib.roundAway (m : ℝ) = m := by
    intro m hm
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    unfold SequenceMachineLib.roundAway
    rw [if_pos hmR, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have htermPos : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    have e : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) =
        2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [e, hsqrt]; norm_num
  have htermNeg : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    have e : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
        -2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [e, hsqrt]; norm_num
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have e : (4 * Real.pi / 3) = (-(2 * Real.pi / 3)) + 2 * Real.pi := by ring
    rw [e, Real.cos_add_two_pi, Real.cos_neg, hcos2]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : (4 * Real.pi / 3) = (-(2 * Real.pi / 3)) + 2 * Real.pi := by ring
    rw [e, Real.sin_add_two_pi, Real.sin_neg, hsin2]
  obtain ⟨k, hk | hk | hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · obtain ⟨_, _, _, hi, _, _⟩ := hblock k
    have hθeq : (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) =
        (2 * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hcos : Real.cos (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
      rw [hθeq, hcos_per, hcos2]
    have hsin : Real.sin (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sqrt 3 / 2 := by
      rw [hθeq, hsin_per, hsin2]
    have hE : A047278.P9168122148482022948.a (3 * k) =
        ((7 * (k : ℤ) + 1 : ℤ) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      rw [hcos, hsin, htermPos]
      push_cast; ring
    have hRHS : A047278 (3 * k + 1) = 7 * (k : ℤ) + 1 := by
      unfold A047278
      have e : 3 * k + 1 - 1 = 3 * k := by omega
      rw [e, hE, hround _ (by omega)]
    rw [hk, hi, hRHS]
  · obtain ⟨_, _, _, _, hi, _⟩ := hblock k
    have hθeq : (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        (4 * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hcos : Real.cos (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
      rw [hθeq, hcos_per, hcos43]
    have hsin : Real.sin (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        -(Real.sqrt 3 / 2) := by
      rw [hθeq, hsin_per, hsin43]
    have hE : A047278.P9168122148482022948.a (3 * k + 1) =
        ((7 * (k : ℤ) + 2 : ℤ) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      rw [hcos, hsin, htermNeg]
      push_cast; ring
    have hRHS : A047278 (3 * k + 1 + 1) = 7 * (k : ℤ) + 2 := by
      unfold A047278
      have e : 3 * k + 1 + 1 - 1 = 3 * k + 1 := by omega
      rw [e, hE, hround _ (by omega)]
    rw [hk, hi, hRHS]
  · obtain ⟨_, _, _, _, _, hi⟩ := hblock k
    have hθeq : (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hcos : Real.cos (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 1 := by
      rw [hθeq, hcos_per, Real.cos_zero]
    have hsin : Real.sin (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
      rw [hθeq, hsin_per, Real.sin_zero]
    have hE : A047278.P9168122148482022948.a (3 * k + 2) =
        ((7 * (k : ℤ) + 6 : ℤ) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      rw [hcos, hsin]
      push_cast; ring
    have hRHS : A047278 (3 * k + 2 + 1) = 7 * (k : ℤ) + 6 := by
      unfold A047278
      have e : 3 * k + 2 + 1 - 1 = 3 * k + 2 := by omega
      rw [e, hE, hround _ (by omega)]
    rw [hk, hi, hRHS]
