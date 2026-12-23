import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(5, n)]-(n+3)` -/
theorem A047243.P6228834509363920075.correct : A047243.P6228834509363920075.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 5 j = j + (1 - j % 2) + 4 * (1 - (j / 4) % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((5 : ℕ) ||| j).testBit i = (j + (1 - j % 2) + 4 * (1 - (j / 4) % 2)).testBit i
    rw [Nat.testBit_lor]
    rcases i with _|_|_|k
    · have hmod : (j + (1 - j % 2) + 4 * (1 - (j / 4) % 2)) % 2 = 1 := by omega
      simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    · have hmod : ((j + (1 - j % 2) + 4 * (1 - (j / 4) % 2)) / 2) % 2 = (j / 2) % 2 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hmod]
    · have hmod : (((j + (1 - j % 2) + 4 * (1 - (j / 4) % 2)) / 2) / 2) % 2 = 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hmod]
    · have hdiv : ((j + (1 - j % 2) + 4 * (1 - (j / 4) % 2)) / 2 / 2 / 2) = j / 2 / 2 / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  have hf_eq : ∀ j : ℕ, P6228834509363920075.f1 j = j + (1 - j % 2) + 4 * (1 - (j / 4) % 2) := by
    intro j
    simp only [P6228834509363920075.f1, SequenceMachineLib.memo_apply]
    exact hlor j
  have hf_bound : ∀ j : ℕ, P6228834509363920075.f1 j ≤ j + 5 := by
    intro j
    rw [hf_eq j]
    omega
  have hf0 : ∀ j : ℕ, j % 8 = 0 → P6228834509363920075.f1 j = j + 5 := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 0 := by omega
    have h2 : (j / 4) % 2 = 0 := by omega
    omega
  have hf2 : ∀ j : ℕ, j % 8 = 2 → P6228834509363920075.f1 j = j + 5 := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 0 := by omega
    have h2 : (j / 4) % 2 = 0 := by omega
    omega
  have hf1 : ∀ j : ℕ, j % 8 = 1 → P6228834509363920075.f1 j = j + 4 := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 1 := by omega
    have h2 : (j / 4) % 2 = 0 := by omega
    omega
  have hf3 : ∀ j : ℕ, j % 8 = 3 → P6228834509363920075.f1 j = j + 4 := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 1 := by omega
    have h2 : (j / 4) % 2 = 0 := by omega
    omega
  have hf4 : ∀ j : ℕ, j % 8 = 4 → P6228834509363920075.f1 j = j + 1 := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 0 := by omega
    have h2 : (j / 4) % 2 = 1 := by omega
    omega
  have hf5 : ∀ j : ℕ, j % 8 = 5 → P6228834509363920075.f1 j = j := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 1 := by omega
    have h2 : (j / 4) % 2 = 1 := by omega
    omega
  have hf6 : ∀ j : ℕ, j % 8 = 6 → P6228834509363920075.f1 j = j + 1 := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 0 := by omega
    have h2 : (j / 4) % 2 = 1 := by omega
    omega
  have hf7 : ∀ j : ℕ, j % 8 = 7 → P6228834509363920075.f1 j = j := by
    intro j hj
    rw [hf_eq j]
    have h1 : j % 2 = 1 := by omega
    have h2 : (j / 4) % 2 = 1 := by omega
    omega
  have hpred : ∀ j : ℕ, (∀ l < j, P6228834509363920075.f1 l < P6228834509363920075.f1 j) ↔ (j % 8 = 0 ∨ j % 8 = 2) := by
    intro j
    constructor
    · intro h
      by_contra hnot
      have hcases : j % 8 = 1 ∨ j % 8 = 3 ∨ j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 ∨ j % 8 = 7 := by omega
      rcases hcases with hj|hj|hj|hj|hj|hj
      · have hlt : j - 1 < j := by omega
        have hlmod : (j - 1) % 8 = 0 := by omega
        have hle := h (j - 1) hlt
        rw [hf0 _ hlmod, hf1 _ hj] at hle
        omega
      · have hlt : j - 1 < j := by omega
        have hlmod : (j - 1) % 8 = 2 := by omega
        have hle := h (j - 1) hlt
        rw [hf2 _ hlmod, hf3 _ hj] at hle
        omega
      · have hlt : j - 4 < j := by omega
        have hlmod : (j - 4) % 8 = 0 := by omega
        have hle := h (j - 4) hlt
        rw [hf0 _ hlmod, hf4 _ hj] at hle
        omega
      · have hlt : j - 5 < j := by omega
        have hlmod : (j - 5) % 8 = 0 := by omega
        have hle := h (j - 5) hlt
        rw [hf0 _ hlmod, hf5 _ hj] at hle
        omega
      · have hlt : j - 4 < j := by omega
        have hlmod : (j - 4) % 8 = 2 := by omega
        have hle := h (j - 4) hlt
        rw [hf2 _ hlmod, hf6 _ hj] at hle
        omega
      · have hlt : j - 1 < j := by omega
        have hlmod : (j - 1) % 8 = 6 := by omega
        have hle := h (j - 1) hlt
        rw [hf6 _ hlmod, hf7 _ hj] at hle
        omega
    · intro hj l hl
      have hfj : P6228834509363920075.f1 j = j + 5 := by
        rcases hj with h|h
        · exact hf0 j h
        · exact hf2 j h
      have hfl := hf_bound l
      omega
  have hcount_formula : ∀ m : ℕ, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) m = 2 * (m / 8) + (if 0 < m % 8 then 1 else 0) + (if 2 < m % 8 then 1 else 0) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have hcases : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
        rcases hcases with h|h|h|h|h|h|h|h <;> rw [Nat.count_succ, ih] <;> split_ifs <;> omega
  have hb0 : P5660519100337839406.a 0 = 2 := by
    have hlt : (0 : ℕ) < ([2, 3] : List ℕ).length := by norm_num
    have h := SequenceMachineLib.rec_of_lt ([2, 3] : List ℕ) (fun n a => a (n - 2) + 6) hlt
    simpa [P5660519100337839406.a] using h
  have hb1 : P5660519100337839406.a 1 = 3 := by
    have hlt : (1 : ℕ) < ([2, 3] : List ℕ).length := by norm_num
    have h := SequenceMachineLib.rec_of_lt ([2, 3] : List ℕ) (fun n a => a (n - 2) + 6) hlt
    simpa [P5660519100337839406.a] using h
  have hb_step : ∀ n : ℕ, 2 ≤ n → P5660519100337839406.a n = P5660519100337839406.a (n - 2) + 6 := by
    intro n hn
    have hlen : ([2, 3] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([2, 3] : List ℕ) (fun n a => a (n - 2) + 6) hlen
    have hlt : n - 2 < n := by omega
    simpa [P5660519100337839406.a, hlt] using h
  have hb_formula : ∀ k : ℕ, P5660519100337839406.a (2 * k) = 2 + 6 * k ∧ P5660519100337839406.a (2 * k + 1) = 3 + 6 * k := by
    intro k
    induction k with
    | zero =>
        constructor <;> norm_num [hb0, hb1]
    | succ k ih =>
        constructor
        · have heq : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [heq, hb_step (2 * k + 2) (by omega)]
          have hsub : 2 * k + 2 - 2 = 2 * k := by omega
          rw [hsub, ih.1]
          ring
        · have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
          rw [heq, hb_step (2 * k + 3) (by omega)]
          have hsub : 2 * k + 3 - 2 = 2 * k + 1 := by omega
          rw [hsub, ih.2]
          ring
  have hnth_val : SequenceMachineLib.nth (fun j => ∀ l < j, P6228834509363920075.f1 l < P6228834509363920075.f1 j) n = (if n % 2 = 0 then 4 * n else 4 * n - 2) := by
    set m0 := (if n % 2 = 0 then 4 * n else 4 * n - 2) with hm0def
    have hm0_pred : m0 % 8 = 0 ∨ m0 % 8 = 2 := by
      by_cases hn : n % 2 = 0
      · have hm0eq : m0 = 4 * n := by rw [hm0def, if_pos hn]
        rw [hm0eq]
        left
        omega
      · have hn1 : n % 2 = 1 := by omega
        have hm0eq : m0 = 4 * n - 2 := by rw [hm0def, if_neg hn]
        rw [hm0eq]
        right
        omega
    have hcount_m0 : Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) m0 = n := by
      rw [hcount_formula]
      by_cases hn : n % 2 = 0
      · have hm0eq : m0 = 4 * n := by rw [hm0def, if_pos hn]
        have hmod : m0 % 8 = 0 := by omega
        rw [hmod]
        simp
        omega
      · have hn1 : n % 2 = 1 := by omega
        have hm0eq : m0 = 4 * n - 2 := by rw [hm0def, if_neg hn]
        have hmod : m0 % 8 = 2 := by omega
        rw [hmod]
        simp
        omega
    have hnth_simple : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) n = m0 := by
      have h := Nat.nth_count (p := fun j => j % 8 = 0 ∨ j % 8 = 2) hm0_pred
      rw [hcount_m0] at h
      exact h
    have hfun : (fun j => ∀ l < j, P6228834509363920075.f1 l < P6228834509363920075.f1 j) = (fun j => j % 8 = 0 ∨ j % 8 = 2) := by
      funext j
      exact propext (hpred j)
    simp only [SequenceMachineLib.nth_eq, hfun]
    exact hnth_simple
  have hspec_rhs : A047243 (n + 1) = (P5660519100337839406.a n : ℤ) := by
    simp [A047243]
  rw [hspec_rhs]
  simp only [P6228834509363920075.a, SequenceMachineLib.memo_apply]
  rw [hnth_val]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have hfval : P6228834509363920075.f1 (4 * n) = 4 * n + 5 := by
      have hmod : (4 * n) % 8 = 0 := by omega
      exact hf0 _ hmod
    have hbval : P5660519100337839406.a n = 2 + 3 * n := by
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [hk, (hb_formula k).1]
      ring
    rw [hfval, hbval]
    push_cast
    ring
  · have hn1 : n % 2 = 1 := by omega
    rw [if_neg hn]
    have hfval : P6228834509363920075.f1 (4 * n - 2) = 4 * n + 3 := by
      have hmod : (4 * n - 2) % 8 = 2 := by omega
      rw [hf2 _ hmod]
      omega
    have hbval : P5660519100337839406.a n = 3 * n := by
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [hk, (hb_formula k).2]
      ring
    rw [hfval, hbval]
    push_cast
    ring
