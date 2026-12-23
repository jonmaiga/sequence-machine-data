import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((1+4x+2x^2)/(1+x))]]` -/
theorem A047383.P10462725355971663894.correct : A047383.P10462725355971663894.Spec := by
  intro n
  have hf0 : SequenceMachineLib.ogf [1, 4, 2] [1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hf1 : SequenceMachineLib.ogf [1, 4, 2] [1, 1] 1 = 3 := by
    have h1 := SequenceMachineLib.ogf_apply [1, 4, 2] [1, 1] 1
    rw [Finset.sum_range_one, hf0] at h1
    have hn1 : ([1, 4, 2] : List ℤ).getD 1 0 = 4 := rfl
    have hd1 : ([1, 1] : List ℤ).getD (1 - 0) 0 = 1 := rfl
    rw [hn1, hd1] at h1
    rw [h1]
    norm_num
  have hf2v : SequenceMachineLib.ogf [1, 4, 2] [1, 1] 2 = -1 := by
    have h2 := SequenceMachineLib.ogf_apply [1, 4, 2] [1, 1] 2
    have hsum : (∑ i ∈ Finset.range 2, ([1, 1] : List ℤ).getD (2 - i) 0 * SequenceMachineLib.ogf [1, 4, 2] [1, 1] i) = 3 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]
      have hd20 : ([1, 1] : List ℤ).getD (1 + 1 - 0) 0 = 0 := rfl
      have hd21 : ([1, 1] : List ℤ).getD (1 + 1 - 1) 0 = 1 := rfl
      rw [hd20, hd21]
      norm_num
    rw [hsum] at h2
    have hn2 : ([1, 4, 2] : List ℤ).getD 2 0 = 2 := rfl
    rw [hn2] at h2
    rw [h2]
    norm_num
  have hrec : ∀ k, SequenceMachineLib.ogf [1, 4, 2] [1, 1] (k + 3) = -SequenceMachineLib.ogf [1, 4, 2] [1, 1] (k + 2) := by
    intro k
    have hlag := SequenceMachineLib.ogf_eq_lags [1, 4, 2] [1, 1] (k + 3) (by show 3 ≤ k + 3; omega) (by show 2 ≤ k + 3 + 1; omega)
    have hlen : ([1, 1] : List ℤ).length - 1 = 1 := rfl
    have hd1 : ([1, 1] : List ℤ).getD (0 + 1) 0 = 1 := rfl
    have e : k + 3 - (0 + 1) = k + 2 := by omega
    have hsum : (∑ j ∈ Finset.range (([1, 1] : List ℤ).length - 1), ([1, 1] : List ℤ).getD (j + 1) 0 * SequenceMachineLib.ogf [1, 4, 2] [1, 1] ((k + 3) - (j + 1))) = SequenceMachineLib.ogf [1, 4, 2] [1, 1] (k + 2) := by
      simp only [hlen, Finset.sum_range_one, hd1, e, one_mul]
    rw [hlag, hsum]
  have hf2f : ∀ k, SequenceMachineLib.ogf [1, 4, 2] [1, 1] (k + 2) = -(-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, pow_zero]
      exact hf2v
    | succ k ihk =>
      have e1 : k + 1 + 2 = k + 3 := by omega
      rw [e1, hrec k, ihk, pow_succ]
      ring
  have hpow_even : ∀ k, (-1 : ℤ) ^ (2 * k) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have e : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [e, pow_add, ihk]
      norm_num
  have hpow_odd : ∀ k, (-1 : ℤ) ^ (2 * k + 1) = -1 := by
    intro k
    rw [pow_succ, hpow_even k]
    norm_num
  have hf_even2 : ∀ k, SequenceMachineLib.ogf [1, 4, 2] [1, 1] (2 * k + 2) = -1 := by
    intro k
    rw [hf2f (2 * k), hpow_even k]
  have hf_odd3 : ∀ k, SequenceMachineLib.ogf [1, 4, 2] [1, 1] (2 * k + 3) = 1 := by
    intro k
    have e : 2 * k + 3 = (2 * k + 1) + 2 := by omega
    rw [e, hf2f (2 * k + 1), hpow_odd k]
    norm_num
  have hSodd : ∀ k, (∑ j ∈ Finset.range ((2 * k + 1) + 1), SequenceMachineLib.ogf [1, 4, 2] [1, 1] j) = 4 := by
    intro k
    induction k with
    | zero =>
      simp only [mul_zero, zero_add]
      rw [Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]
      norm_num
    | succ k ihk =>
      have e : 2 * (k + 1) + 1 + 1 = ((2 * k + 1) + 1 + 1) + 1 := by omega
      have hA : SequenceMachineLib.ogf [1, 4, 2] [1, 1] ((2 * k + 1) + 1) = -1 := by
        have ea : (2 * k + 1) + 1 = 2 * k + 2 := by omega
        rw [ea]
        exact hf_even2 k
      have hB : SequenceMachineLib.ogf [1, 4, 2] [1, 1] ((2 * k + 1) + 1 + 1) = 1 := by
        have eb : (2 * k + 1) + 1 + 1 = 2 * k + 3 := by omega
        rw [eb]
        exact hf_odd3 k
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ihk, hA, hB]
      norm_num
  have hSeven2 : ∀ k, (∑ j ∈ Finset.range (((2 * k + 1) + 1) + 1), SequenceMachineLib.ogf [1, 4, 2] [1, 1] j) = 3 := by
    intro k
    have hA : SequenceMachineLib.ogf [1, 4, 2] [1, 1] ((2 * k + 1) + 1) = -1 := by
      have ea : (2 * k + 1) + 1 = 2 * k + 2 := by omega
      rw [ea]
      exact hf_even2 k
    rw [Finset.sum_range_succ, hSodd k, hA]
    norm_num
  have hSodd_next : ∀ k, (∑ j ∈ Finset.range (((2 * k + 1) + 1 + 1) + 1), SequenceMachineLib.ogf [1, 4, 2] [1, 1] j) = 4 := by
    intro k
    have e : ((2 * k + 1) + 1 + 1) + 1 = (2 * (k + 1) + 1) + 1 := by omega
    rw [e]
    exact hSodd (k + 1)
  have ha_eq : ∀ m, P10462725355971663894.a m = ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (j + 1), SequenceMachineLib.ogf [1, 4, 2] [1, 1] i := by
    intro m
    show (∑ j ∈ Finset.range (m + 1), P10462725355971663894.f1 j) = ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (j + 1), SequenceMachineLib.ogf [1, 4, 2] [1, 1] i
    apply Finset.sum_congr rfl
    intro j _
    show (∑ i ∈ Finset.range (j + 1), P10462725355971663894.f2 i) = ∑ i ∈ Finset.range (j + 1), SequenceMachineLib.ogf [1, 4, 2] [1, 1] i
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have ha_even : ∀ k, P10462725355971663894.a (2 * k) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      rw [ha_eq]
      simp only [mul_zero, zero_add]
      rw [Finset.sum_range_one]
      simp only [zero_add, Finset.sum_range_one, hf0]
      norm_num
    | succ k ihk =>
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [e, ha_eq, Finset.sum_range_succ, Finset.sum_range_succ, ← ha_eq (2 * k), ihk, hSodd k, hSeven2 k]
      push_cast
      ring
  have ha_odd : ∀ k, P10462725355971663894.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      rw [ha_eq]
      simp only [mul_zero, zero_add]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]
      norm_num
    | succ k ihk =>
      have e : 2 * (k + 1) + 1 = ((2 * k + 1) + 1 + 1) := by omega
      rw [e, ha_eq, Finset.sum_range_succ, Finset.sum_range_succ, ← ha_eq (2 * k + 1), ihk, hSeven2 k, hSodd_next k]
      push_cast
      ring
  have hceil_even : ∀ k, A047383 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    show A047383.P13166064916328592741.a (2 * k + 1 - 1) = 7 * (k : ℤ) + 1
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    simp only [A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply]
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil_odd : ∀ k, A047383 (2 * k + 1 + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    show A047383.P13166064916328592741.a (2 * k + 1 + 1 - 1) = 7 * (k : ℤ) + 5
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]
    simp only [A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply]
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [ha_even k, hceil_even k]
  · rw [ha_odd k, hceil_odd k]
