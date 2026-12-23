import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(∑[dr(n^3)/3])` -/
theorem A047242.P10862721817203567900.correct : A047242.P10862721817203567900.Spec := by
  intro n
  have hdr : ∀ j : ℕ, j ≠ 0 →
      SequenceMachineLib.digitalRoot ((j : ℤ) ^ 3) =
        if j % 3 = 0 then 9 else if j % 3 = 1 then 1 else 8 := by
    intro j hj
    obtain ⟨q, r, hr, hjj⟩ : ∃ q r : ℕ, r < 9 ∧ j = 9 * q + r := by
      refine ⟨j / 9, j % 9, Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    subst hjj
    have hpos : 0 < (9 * q + r) ^ 3 := pow_pos (by omega) 3
    have hmod9 : (9 * q + r) ^ 3 % 9 = r ^ 3 % 9 := by
      rw [Nat.pow_mod]
      have h9 : (9 * q + r) % 9 = r := by omega
      rw [h9]
    have hmod3 : (9 * q + r) % 3 = r % 3 := by omega
    have hb : (0 : ℤ) < ((9 * q + r : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 9 * q + r by omega)
    have hne : (((9 * q + r : ℕ) : ℤ) ^ 3) ≠ 0 := ne_of_gt (pow_pos hb 3)
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne]
    simp only [Int.natAbs_pow, Int.natAbs_natCast]
    interval_cases r <;> split_ifs <;> omega
  have hf : ∀ j : ℕ, j ≠ 0 → P10862721817203567900.f1 j =
      if j % 3 = 0 then (3 : ℚ) else if j % 3 = 1 then (1 : ℚ) / 3 else (8 : ℚ) / 3 := by
    intro j hj
    simp only [P10862721817203567900.f1, SequenceMachineLib.memo_apply, Nat.cast_pow]
    rw [hdr j hj]
    split_ifs <;> norm_num
  have hf0 : P10862721817203567900.f1 0 = 0 := by
    norm_num [P10862721817203567900.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.digitalRoot]
  have hf1v : P10862721817203567900.f1 1 = (1 : ℚ) / 3 := by
    rw [hf 1 (by norm_num)]
    norm_num
  have hf2v : P10862721817203567900.f1 2 = (8 : ℚ) / 3 := by
    rw [hf 2 (by norm_num)]
    norm_num
  have hthree : ∀ n : ℕ,
      P10862721817203567900.f1 (n + 1) + P10862721817203567900.f1 (n + 2) +
        P10862721817203567900.f1 (n + 3) = 6 := by
    intro n
    rw [hf (n + 1) (by omega), hf (n + 2) (by omega), hf (n + 3) (by omega)]
    obtain (h | h | h) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      omega
    · have e1 : (n + 1) % 3 = 1 := by omega
      have e2 : (n + 2) % 3 = 2 := by omega
      have e3 : (n + 3) % 3 = 0 := by omega
      rw [e1, e2, e3]
      norm_num
    · have e1 : (n + 1) % 3 = 2 := by omega
      have e2 : (n + 2) % 3 = 0 := by omega
      have e3 : (n + 3) % 3 = 1 := by omega
      rw [e1, e2, e3]
      norm_num
    · have e1 : (n + 1) % 3 = 0 := by omega
      have e2 : (n + 2) % 3 = 1 := by omega
      have e3 : (n + 3) % 3 = 2 := by omega
      rw [e1, e2, e3]
      norm_num
  have hsum3 : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 4), P10862721817203567900.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P10862721817203567900.f1 j) + 6 := by
    intro m
    nth_rewrite 1 [show m + 4 = (m + 3) + 1 by ring]
    rw [Finset.sum_range_succ]
    nth_rewrite 1 [show m + 3 = (m + 2) + 1 by ring]
    rw [Finset.sum_range_succ]
    nth_rewrite 1 [show m + 2 = (m + 1) + 1 by ring]
    rw [Finset.sum_range_succ]
    have h3 := hthree m
    linarith
  have hsum : ∀ q r : ℕ, r < 3 →
      (∑ j ∈ Finset.range (3 * q + r + 1), P10862721817203567900.f1 j) =
        6 * (q : ℚ) + (if r = 0 then 0 else if r = 1 then (1 : ℚ) / 3 else 3) := by
    intro q r hr
    induction q with
    | zero =>
        interval_cases r <;>
          simp [Finset.sum_range_succ, hf0, hf1v, hf2v] <;> norm_num
    | succ q ih =>
        rw [show 3 * (q + 1) + r + 1 = (3 * q + r) + 4 by ring, hsum3 (3 * q + r), ih]
        push_cast
        ring
  have hRHS : ∀ k : ℕ, A047242.P3888921886104642664.a k =
      (k : ℤ) + ⌊(k : ℚ) / 3⌋ + ⌊2 * (k : ℚ) / 3⌋ := by
    intro k
    have harg : (((2 * (k + 1) : ℤ) - 2 : ℚ) / 3) = 2 * (k : ℚ) / 3 := by
      push_cast
      ring
    simp only [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply, harg]
  obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  subst hn
  have hq : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.zero_le q
  simp only [A047242, Nat.add_sub_cancel, hRHS]
  simp only [P10862721817203567900.a, SequenceMachineLib.memo_apply]
  rw [hsum q r hr]
  interval_cases r
  · rw [if_pos rfl]
    have hf1 : ⌊(((3 * q + 0 : ℕ) : ℚ) / 3)⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(2 * (((3 * q + 0 : ℕ) : ℚ)) / 3)⌋ = 2 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈6 * (q : ℚ) + 0⌉ = 6 * (q : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf1, hf2, hc]
    push_cast
    ring
  · rw [if_neg (show ¬ (1 : ℕ) = 0 by norm_num), if_pos rfl]
    have hf1 : ⌊(((3 * q + 1 : ℕ) : ℚ) / 3)⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(2 * (((3 * q + 1 : ℕ) : ℚ)) / 3)⌋ = 2 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈6 * (q : ℚ) + (1 : ℚ) / 3⌉ = 6 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf1, hf2, hc]
    push_cast
    ring
  · rw [if_neg (show ¬ (2 : ℕ) = 0 by norm_num), if_neg (show ¬ (2 : ℕ) = 1 by norm_num)]
    have hf1 : ⌊(((3 * q + 2 : ℕ) : ℚ) / 3)⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(2 * (((3 * q + 2 : ℕ) : ℚ)) / 3)⌋ = 2 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : ⌈6 * (q : ℚ) + 3⌉ = 6 * (q : ℤ) + 3 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf1, hf2, hc]
    push_cast
    ring
