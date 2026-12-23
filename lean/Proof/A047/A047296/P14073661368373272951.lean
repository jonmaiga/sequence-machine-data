import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(cosh((n-1)%3))]+1` -/
theorem A047296.P14073661368373272951.correct : A047296.P14073661368373272951.Spec := by
  intro n
  have hexp_gt : (27 : ℝ) / 10 < Real.exp 1 := by
    first
      | linarith [Real.exp_one_gt_d9]
      | norm_num
  have hexp_lt : Real.exp 1 < (28 : ℝ) / 10 := by
    first
      | linarith [Real.exp_one_lt_d9]
      | norm_num
  have hcosh_eq : ∀ x : ℝ, Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := by
    intro x
    first
      | exact Real.cosh_eq x
      | rfl
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hexp2_gt7 : (7 : ℝ) < Real.exp 2 := by
    rw [hexp2_eq]
    nlinarith [mul_pos (show (0 : ℝ) < Real.exp 1 - 27 / 10 by linarith) (show (0 : ℝ) < Real.exp 1 + 27 / 10 by linarith [Real.exp_pos 1])]
  have hexp2_lt : Real.exp 2 < 784 / 100 := by
    rw [hexp2_eq]
    nlinarith [mul_pos (show (0 : ℝ) < 28 / 10 - Real.exp 1 by linarith) (show (0 : ℝ) < 28 / 10 + Real.exp 1 by linarith [Real.exp_pos 1])]
  have hinv1 : Real.exp (-1) < 1 / (27 / 10) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp_gt
  have hinv2 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp2_gt7
  have hcosh1_gt : 1 < Real.cosh 1 := by
    rw [hcosh_eq]
    linarith [hexp_gt, hinv1, Real.exp_pos (-1)]
  have hcosh1_le : Real.cosh 1 ≤ 2 := by
    rw [hcosh_eq]
    linarith [hexp_lt, hinv1, Real.exp_pos (-1)]
  have hcosh2_gt : 3 < Real.cosh 2 := by
    rw [hcosh_eq]
    linarith [hexp2_gt7, Real.exp_pos (-2)]
  have hcosh2_le : Real.cosh 2 ≤ 4 := by
    rw [hcosh_eq]
    linarith [hexp2_lt, hinv2, Real.exp_pos (-2)]
  have hceil1 : ⌈Real.cosh (1 : ℝ)⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  have hceil2 : ⌈Real.cosh (2 : ℝ)⌉ = 4 := by
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  have htmod_nat : ∀ m : ℕ, Int.tmod (m : ℤ) 3 = ((m % 3 : ℕ) : ℤ) := by
    intro m
    rfl
  have ht0 : Int.tmod (((0 : ℕ) : ℤ) - 1) 3 = -1 := by decide
  have hf0 : P14073661368373272951.f1 0 = 2 := by
    simp only [P14073661368373272951.f1, SequenceMachineLib.memo_apply, ht0]
    push_cast
    rw [Real.cosh_neg]
    exact hceil1
  have hf_form : ∀ j : ℕ, 1 ≤ j → P14073661368373272951.f1 j = ⌈Real.cosh ((((j - 1) % 3 : ℕ) : ℤ) : ℝ)⌉ := by
    intro j hj
    have hcast : ((j : ℤ) - 1) = (((j - 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hj, Nat.cast_one]
    simp only [P14073661368373272951.f1, SequenceMachineLib.memo_apply]
    rw [hcast, htmod_nat]
  have hf1v : P14073661368373272951.f1 1 = 1 := by
    rw [hf_form 1 (by norm_num)]
    simp
  have hf2v : P14073661368373272951.f1 2 = 2 := by
    rw [hf_form 2 (by norm_num)]
    simp [hceil1]
  have hf3v : P14073661368373272951.f1 3 = 4 := by
    rw [hf_form 3 (by norm_num)]
    simp [hceil2]
  have hper : ∀ j : ℕ, 1 ≤ j → P14073661368373272951.f1 (j + 3) = P14073661368373272951.f1 j := by
    intro j hj
    rw [hf_form (j + 3) (by omega), hf_form j hj]
    have hmod : (j + 3 - 1) % 3 = (j - 1) % 3 := by omega
    rw [hmod]
  have hBrec : ∀ n : ℕ, 4 ≤ n → P14236419836244817206.a n = P14236419836244817206.a (n - 1) + P14236419836244817206.a (n - 3) - P14236419836244817206.a (n - 4) := by
    intro n hn
    have hlen : ([3, 4, 6, 10] : List ℤ).length ≤ n := hn
    simp only [P14236419836244817206.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hB0 : P14236419836244817206.a 0 = 3 := by
    simp [P14236419836244817206.a, SequenceMachineLib.rec_of_lt]
  have hB1 : P14236419836244817206.a 1 = 4 := by
    simp [P14236419836244817206.a, SequenceMachineLib.rec_of_lt]
  have hB2 : P14236419836244817206.a 2 = 6 := by
    simp [P14236419836244817206.a, SequenceMachineLib.rec_of_lt]
  have hB3 : P14236419836244817206.a 3 = 10 := by
    simp [P14236419836244817206.a, SequenceMachineLib.rec_of_lt]
  have hLdef : ∀ k : ℕ, P14073661368373272951.a k = (∑ j ∈ Finset.range (k + 1), P14073661368373272951.f1 j) + 1 := by
    intro k
    simp only [P14073661368373272951.a, SequenceMachineLib.memo_apply]
  have hL0 : P14073661368373272951.a 0 = 3 := by
    simp [hLdef 0, Finset.sum_range_succ, hf0]
  have hL1 : P14073661368373272951.a 1 = 4 := by
    simp [hLdef 1, Finset.sum_range_succ, hf0, hf1v]
  have hL2 : P14073661368373272951.a 2 = 6 := by
    simp [hLdef 2, Finset.sum_range_succ, hf0, hf1v, hf2v]
  have hL3 : P14073661368373272951.a 3 = 10 := by
    simp [hLdef 3, Finset.sum_range_succ, hf0, hf1v, hf2v, hf3v]
  have hLsucc : ∀ k : ℕ, P14073661368373272951.a (k + 1) = P14073661368373272951.a k + P14073661368373272951.f1 (k + 1) := by
    intro k
    rw [hLdef (k + 1), hLdef k, Finset.sum_range_succ]
    ring
  have hmain : ∀ n : ℕ, P14073661368373272951.a n = P14236419836244817206.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n
        · rw [hL0, hB0]
        · rw [hL1, hB1]
        · rw [hL2, hB2]
        · rw [hL3, hB3]
      · have hn : 4 ≤ n := by omega
        rw [hBrec n hn, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        have hstepn : P14073661368373272951.a n = P14073661368373272951.a (n - 1) + P14073661368373272951.f1 n := by
          have h := hLsucc (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have hstep3 : P14073661368373272951.a (n - 3) = P14073661368373272951.a (n - 4) + P14073661368373272951.f1 (n - 3) := by
          have h := hLsucc (n - 4)
          rwa [show n - 4 + 1 = n - 3 by omega] at h
        have hfn : P14073661368373272951.f1 n = P14073661368373272951.f1 (n - 3) := by
          have h := hper (n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at h
        rw [hstepn, hstep3, hfn]
        ring
  rw [hmain n]
  simp [A047296]
