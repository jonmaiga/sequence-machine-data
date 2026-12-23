import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(cosh((n-1)%3))]` -/
theorem A047370.P5747794511918571516.correct : A047370.P5747794511918571516.Spec := by
  intro n
  rw [show A047370 (n + 1) = P11008166849489389461.a n by simp [A047370]]
  have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hinv1 : (Real.exp 1)⁻¹ < 1 := by
    calc (Real.exp 1)⁻¹ < (1 : ℝ)⁻¹ := by
          gcongr <;> linarith [hexp_gt]
      _ = 1 := inv_one
  have he2_gt : (7 : ℝ) < (Real.exp 1) ^ 2 := by
    nlinarith [hexp_gt, Real.exp_pos 1]
  have he2_lt : (Real.exp 1) ^ 2 < (7.39 : ℝ) := by
    nlinarith [hexp_lt, hexp_gt, Real.exp_pos 1]
  have hinv2 : ((Real.exp 1) ^ 2)⁻¹ < (0.2 : ℝ) := by
    calc ((Real.exp 1) ^ 2)⁻¹ < (5 : ℝ)⁻¹ := by
          gcongr <;> linarith [he2_gt]
      _ = (0.2 : ℝ) := by norm_num
  have hcosh1_bounds : (1 : ℝ) < Real.cosh 1 ∧ Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hinv_pos : (0 : ℝ) < (Real.exp 1)⁻¹ := by positivity
    constructor <;> linarith [hexp_gt, hexp_lt, hinv1, hinv_pos]
  have hcosh2_bounds : (3 : ℝ) < Real.cosh 2 ∧ Real.cosh 2 ≤ 4 := by
    rw [Real.cosh_eq]
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.exp_add]
      ring
    rw [hexp2, Real.exp_neg, hexp2]
    have hinv_pos : (0 : ℝ) < ((Real.exp 1) ^ 2)⁻¹ := by positivity
    constructor <;> linarith [he2_gt, he2_lt, hinv2, hinv_pos]
  have hcosh0 : ⌈Real.cosh (0 : ℝ)⌉ = 1 := by simp
  have hcosh1 : ⌈Real.cosh (1 : ℝ)⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast
      linarith [hcosh1_bounds.1]
    · push_cast
      linarith [hcosh1_bounds.2]
  have hcosh2 : ⌈Real.cosh (2 : ℝ)⌉ = 4 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast
      linarith [hcosh2_bounds.1]
    · push_cast
      linarith [hcosh2_bounds.2]
  have hf0 : P5747794511918571516.f1 0 = 2 := by
    show ⌈Real.cosh (Int.tmod (((0 : ℕ) : ℤ) - 1) 3 : ℝ)⌉ = 2
    have ht : Int.tmod (((0 : ℕ) : ℤ) - 1) 3 = -1 := by decide
    rw [ht]
    simp only [Int.cast_neg, Int.cast_one]
    rw [Real.cosh_neg]
    exact hcosh1
  have hf1 : P5747794511918571516.f1 1 = 1 := by
    show ⌈Real.cosh (Int.tmod (((1 : ℕ) : ℤ) - 1) 3 : ℝ)⌉ = 1
    have ht : Int.tmod (((1 : ℕ) : ℤ) - 1) 3 = 0 := by decide
    rw [ht]
    simp only [Int.cast_zero]
    exact hcosh0
  have hf2 : P5747794511918571516.f1 2 = 2 := by
    show ⌈Real.cosh (Int.tmod (((2 : ℕ) : ℤ) - 1) 3 : ℝ)⌉ = 2
    have ht : Int.tmod (((2 : ℕ) : ℤ) - 1) 3 = 1 := by decide
    rw [ht]
    simp only [Int.cast_one]
    exact hcosh1
  have hf3 : P5747794511918571516.f1 3 = 4 := by
    show ⌈Real.cosh (Int.tmod (((3 : ℕ) : ℤ) - 1) 3 : ℝ)⌉ = 4
    have ht : Int.tmod (((3 : ℕ) : ℤ) - 1) 3 = 2 := by decide
    rw [ht]
    push_cast
    exact hcosh2
  have hf_period : ∀ t : ℕ, P5747794511918571516.f1 (t + 4) = P5747794511918571516.f1 (t + 1) := by
    intro t
    show ⌈Real.cosh (Int.tmod (((t + 4 : ℕ) : ℤ) - 1) 3 : ℝ)⌉ =
      ⌈Real.cosh (Int.tmod (((t + 1 : ℕ) : ℤ) - 1) 3 : ℝ)⌉
    have htm : Int.tmod (((t + 4 : ℕ) : ℤ) - 1) 3 = Int.tmod (((t + 1 : ℕ) : ℤ) - 1) 3 := by
      have e1 : (((t + 4 : ℕ) : ℤ) - 1) = (((t + 3 : ℕ) : ℤ)) := by
        push_cast
        ring
      have e2 : (((t + 1 : ℕ) : ℤ) - 1) = (((t : ℕ) : ℤ)) := by
        push_cast
        ring
      rw [e1, e2]
      have a1 : Int.tmod (((t + 3 : ℕ) : ℤ)) 3 = (((t + 3) % 3 : ℕ) : ℤ) := by
        simp [Int.tmod]
      have a2 : Int.tmod (((t : ℕ) : ℤ)) 3 = (((t % 3 : ℕ) : ℤ)) := by
        simp [Int.tmod]
      rw [a1, a2]
      congr 1
      omega
    rw [htm]
  have ha0 : P5747794511918571516.a 0 = 2 := by
    show (∑ j ∈ Finset.range (0 + 1), P5747794511918571516.f1 j) = 2
    simp [hf0]
  have ha1 : P5747794511918571516.a 1 = 3 := by
    show (∑ j ∈ Finset.range (1 + 1), P5747794511918571516.f1 j) = 3
    simp [Finset.sum_range_succ, hf0, hf1]
  have ha2 : P5747794511918571516.a 2 = 5 := by
    show (∑ j ∈ Finset.range (2 + 1), P5747794511918571516.f1 j) = 5
    simp [Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P5747794511918571516.a 3 = 9 := by
    show (∑ j ∈ Finset.range (3 + 1), P5747794511918571516.f1 j) = 9
    simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha_succ : ∀ m : ℕ, P5747794511918571516.a (m + 1) =
      P5747794511918571516.a m + P5747794511918571516.f1 (m + 1) := by
    intro m
    show (∑ j ∈ Finset.range (m + 1 + 1), P5747794511918571516.f1 j) =
      (∑ j ∈ Finset.range (m + 1), P5747794511918571516.f1 j) + P5747794511918571516.f1 (m + 1)
    rw [Finset.sum_range_succ]
  have hb0 : P11008166849489389461.a 0 = 2 :=
    SequenceMachineLib.rec_of_lt [2, 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb1 : P11008166849489389461.a 1 = 3 :=
    SequenceMachineLib.rec_of_lt [2, 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb2 : P11008166849489389461.a 2 = 5 :=
    SequenceMachineLib.rec_of_lt [2, 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb3 : P11008166849489389461.a 3 = 9 :=
    SequenceMachineLib.rec_of_lt [2, 3, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : n < 4
    · interval_cases n
      · rw [ha0, hb0]
      · rw [ha1, hb1]
      · rw [ha2, hb2]
      · rw [ha3, hb3]
    · have hn4' : 4 ≤ n := by omega
      have hrec_b : P11008166849489389461.a n =
          P11008166849489389461.a (n - 1) + P11008166849489389461.a (n - 3) -
            P11008166849489389461.a (n - 4) := by
        have hlen : ([2, 3, 5, 9] : List ℤ).length ≤ n := by
          show 4 ≤ n
          omega
        have h := SequenceMachineLib.rec_of_le ([2, 3, 5, 9] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
        dsimp only at h
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
          if_pos (show n - 4 < n by omega)] at h
        exact h
      rw [hrec_b, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
      have ha_n : P5747794511918571516.a n =
          P5747794511918571516.a (n - 1) + P5747794511918571516.f1 n := by
        have h := ha_succ (n - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      have ha_n3 : P5747794511918571516.a (n - 3) =
          P5747794511918571516.a (n - 4) + P5747794511918571516.f1 (n - 3) := by
        have h := ha_succ (n - 4)
        rwa [show n - 4 + 1 = n - 3 by omega] at h
      have hf_eq : P5747794511918571516.f1 n = P5747794511918571516.f1 (n - 3) := by
        have h := hf_period (n - 4)
        rwa [show n - 4 + 4 = n by omega, show n - 4 + 1 = n - 3 by omega] at h
      rw [ha_n, ha_n3, hf_eq]
      ring
