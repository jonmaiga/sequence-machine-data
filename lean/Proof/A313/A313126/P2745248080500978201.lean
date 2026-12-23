import SequenceMachineLib.Basic
import SequenceMachineLib.Ogf
import Mathlib.Tactic
import Prog.A313.A3131

private lemma a128834_closed (n : ℕ) :
    A128834 n = match n % 6 with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | 3 => 0
      | 4 => -1
      | _ => -1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A128834, A128834.P4430347604004376390.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_zero]
    | 1 =>
      simp [A128834, A128834.P4430347604004376390.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A128834, A128834.P4430347604004376390.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 2) (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        List.getD_cons_succ, List.getD_cons_zero,
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, h1, h2]
      have : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
      interval_cases h : m % 6 <;>
        (simp only [show (m + 1) % 6 = (m % 6 + 1) % 6 by omega,
           show (m + 2) % 6 = (m % 6 + 2) % 6 by omega, h]
         norm_num)

private lemma a131735_closed (n : ℕ) :
    A131735 n = match n % 6 with
      | 0 => 0
      | 1 => 0
      | 2 => 1
      | 3 => 1
      | 4 => 1
      | _ => 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A131735, A131735.P13276000273231792299.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_zero]
    | 1 =>
      simp [A131735, A131735.P13276000273231792299.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero]
    | 2 =>
      simp [A131735, A131735.P13276000273231792299.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ]
    | 3 =>
      simp [A131735, A131735.P13276000273231792299.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ]
    | 4 =>
      simp [A131735, A131735.P13276000273231792299.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ]
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A131735, A131735.P13276000273231792299.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 5) (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        List.getD_cons_succ, List.getD_cons_zero,
        show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
        show m + 5 - 5 = m by omega, h1, h2, h3, h4, h5]
      have : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
      interval_cases h : m % 6 <;>
        (simp only [show (m + 1) % 6 = (m % 6 + 1) % 6 by omega,
           show (m + 2) % 6 = (m % 6 + 2) % 6 by omega,
           show (m + 3) % 6 = (m % 6 + 3) % 6 by omega,
           show (m + 4) % 6 = (m % 6 + 4) % 6 by omega,
           show (m + 5) % 6 = (m % 6 + 5) % 6 by omega, h]
         norm_num)

private lemma sum_a131735 (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), A131735 j) =
      4 * ((n / 6 : ℕ) : ℤ) + match n % 6 with
        | 0 => 0
        | 1 => 0
        | 2 => 1
        | 3 => 2
        | 4 => 3
        | _ => 4 := by
  induction n with
  | zero =>
    simp [a131735_closed]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, a131735_closed (m + 1)]
    have : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h : m % 6 <;>
      (simp only [show (m + 1) % 6 = (m % 6 + 1) % 6 by omega,
         show (m + 1) / 6 = m / 6 + (if m % 6 = 5 then 1 else 0) by
           split_ifs <;> omega, h]
       norm_num
       try omega)

private lemma a004525_closed (n : ℕ) :
    A004525 n = 2 * ((n / 4 : ℕ) : ℤ) + if n % 4 = 0 then 0 else 1 := by
  simp only [A004525, A004525.P4158271949796742323.a, SequenceMachineLib.memo_apply]
  have hf : ⌊(n : ℚ) / 4⌋ = (n / 4 : ℕ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast (by omega : (n / 4) * 4 ≤ n)
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast (by omega : n < (n / 4 + 1) * 4)
  have hc : ⌈(n : ℚ) / 4⌉ = (n / 4 : ℕ) + if n % 4 = 0 then 0 else 1 := by
    rw [Int.ceil_eq_iff]
    by_cases h0 : n % 4 = 0
    · simp only [h0, ↓reduceIte, add_zero]
      constructor
      · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
        have : (n / 4) * 4 = n := by omega
        have hcast : ((n / 4 : ℕ) : ℚ) * 4 = (n : ℚ) := by exact_mod_cast this
        rw [Int.cast_natCast]
        linarith
      · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
        have : n ≤ (n / 4) * 4 := by omega
        exact_mod_cast this
    · simp only [h0, ↓reduceIte]
      constructor
      · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
        have : (n / 4) * 4 < n := by omega
        have hcast : ((n / 4 : ℕ) : ℚ) * 4 < (n : ℚ) := by exact_mod_cast this
        rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
        linarith
      · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
        exact_mod_cast (by omega : n ≤ (n / 4 + 1) * 4)
  rw [hf, hc]
  omega

private lemma a002264_closed (n : ℕ) :
    A002264 n = ((n / 3 : ℕ) : ℤ) := by
  simp only [A002264, A002264.P5647656940077635922.a, SequenceMachineLib.memo_apply]
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
    exact_mod_cast (by omega : (n / 3) * 3 ≤ n)
  · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
    exact_mod_cast (by omega : n < (n / 3 + 1) * 3)

theorem A313126.P2745248080500978201.correct : A313126.P2745248080500978201.Spec := by
  intro n
  simp only [A313126, A313126.P2745248080500978201.a, A313126.P2745248080500978201.f1,
    A313126.P11597078416560143332.a, A313754, A313754.P6499129976907502351.a,
    A314903, A314903.P4262956308037847245.a, SequenceMachineLib.memo_apply,
    sum_a131735, a002264_closed, a128834_closed, a004525_closed]
  have hq : ∃ q r : ℕ, n = 12 * q + r ∧ r < 12 :=
    ⟨n / 12, n % 12, (Nat.div_add_mod n 12).symm, Nat.mod_lt n (by norm_num)⟩
  rcases hq with ⟨q, r, rfl, hr⟩
  have h4 : (12 * q + r) / 4 = 3 * q + r / 4 := by omega
  have h4m : (12 * q + r) % 4 = r % 4 := by omega
  have h6 : (12 * q + r) / 6 = 2 * q + r / 6 := by omega
  have h6m : (12 * q + r) % 6 = r % 6 := by omega
  have h3 : (12 * q + r + 1) / 3 = 4 * q + (r + 1) / 3 := by omega
  simp only [h4, h4m, h6, h6m, h3]
  have ht1 : (2 * ((3 * q + r / 4 : ℕ) : ℤ) + if r % 4 = 0 then 0 else 1).toNat =
      6 * q + (2 * (r / 4) + if r % 4 = 0 then 0 else 1) := by
    by_cases h0 : r % 4 = 0 <;> simp [h0] <;> omega
  have ht2 : (((12 * q + r : ℕ) : ℤ) - (2 * ((3 * q + r / 4 : ℕ) : ℤ) + if r % 4 = 0 then 0 else 1)).toNat =
      6 * q + (r - (2 * (r / 4) + if r % 4 = 0 then 0 else 1)) := by
    by_cases h0 : r % 4 = 0 <;> simp [h0] <;> omega
  simp only [ht1, ht2, Nat.mul_add_mod]
  interval_cases r <;> norm_num <;> omega
