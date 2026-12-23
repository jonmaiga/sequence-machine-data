import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[(n+1)²%7+n]` -/
theorem A047383.P10476729078543345648.correct : A047383.P10476729078543345648.Spec := by
  intro n
  set P : ℕ → Prop := fun j => ∀ l < j, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 j with hPdef
  have hf_eq : ∀ m, A047383.P10476729078543345648.f1 m = (m + 1) ^ 2 % 7 + m := by
    intro m
    simp only [A047383.P10476729078543345648.f1, SequenceMachineLib.memo_apply]
  have hper : ∀ m, (m + 8) ^ 2 % 7 = (m + 1) ^ 2 % 7 := by
    intro m
    have h : (m + 8) ^ 2 = (m + 1) ^ 2 + (2 * m + 9) * 7 := by ring
    rw [h, Nat.add_mul_mod_self_right]
  have hf7 : ∀ m, A047383.P10476729078543345648.f1 (m + 7) = A047383.P10476729078543345648.f1 m + 7 := by
    intro m
    rw [hf_eq, hf_eq]
    have h : ((m + 7) + 1) ^ 2 % 7 = (m + 1) ^ 2 % 7 := hper m
    rw [h]
    ring
  have hf_block : ∀ k t, A047383.P10476729078543345648.f1 (7 * k + t) = 7 * k + A047383.P10476729078543345648.f1 t := by
    intro k t
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ]
      rw [show 7 * k + 7 + t = (7 * k + t) + 7 by ring, hf7, ih]
      ring
  have hf0v : A047383.P10476729078543345648.f1 0 = 1 := by rw [hf_eq]; norm_num
  have hf1v : A047383.P10476729078543345648.f1 1 = 5 := by rw [hf_eq]; norm_num
  have hf2v : A047383.P10476729078543345648.f1 2 = 4 := by rw [hf_eq]; norm_num
  have hf3v : A047383.P10476729078543345648.f1 3 = 5 := by rw [hf_eq]; norm_num
  have hf4v : A047383.P10476729078543345648.f1 4 = 8 := by rw [hf_eq]; norm_num
  have hf5v : A047383.P10476729078543345648.f1 5 = 6 := by rw [hf_eq]; norm_num
  have hf6v : A047383.P10476729078543345648.f1 6 = 6 := by rw [hf_eq]; norm_num
  have hfb0 : ∀ k, A047383.P10476729078543345648.f1 (7 * k) = 7 * k + 1 := by
    intro k
    rw [show 7 * k = 7 * k + 0 by ring, hf_block, hf0v]
  have hfb1 : ∀ k, A047383.P10476729078543345648.f1 (7 * k + 1) = 7 * k + 5 := by
    intro k; rw [hf_block, hf1v]
  have hfb2 : ∀ k, A047383.P10476729078543345648.f1 (7 * k + 2) = 7 * k + 4 := by
    intro k; rw [hf_block, hf2v]
  have hfb3 : ∀ k, A047383.P10476729078543345648.f1 (7 * k + 3) = 7 * k + 5 := by
    intro k; rw [hf_block, hf3v]
  have hfb4 : ∀ k, A047383.P10476729078543345648.f1 (7 * k + 4) = 7 * k + 8 := by
    intro k; rw [hf_block, hf4v]
  have hfb5 : ∀ k, A047383.P10476729078543345648.f1 (7 * k + 5) = 7 * k + 6 := by
    intro k; rw [hf_block, hf5v]
  have hfb6 : ∀ k, A047383.P10476729078543345648.f1 (7 * k + 6) = 7 * k + 6 := by
    intro k; rw [hf_block, hf6v]
  have hf_le : ∀ l, A047383.P10476729078543345648.f1 l ≤ l + 4 := by
    intro l
    obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < 7 ∧ l = 7 * k + t := ⟨l / 7, l % 7, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases t <;> rw [hf_block] <;> simp only [hf0v, hf1v, hf2v, hf3v, hf4v, hf5v, hf6v] <;> omega
  have hrec1 : ∀ k, P (7 * k + 1) := by
    intro k
    show ∀ l < 7 * k + 1, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k + 1)
    intro l hl
    rw [hfb1 k]
    have hle := hf_le l
    omega
  have hrec4 : ∀ k, P (7 * k + 4) := by
    intro k
    show ∀ l < 7 * k + 4, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k + 4)
    intro l hl
    rw [hfb4 k]
    have hle := hf_le l
    omega
  have hnot0 : ∀ k, 0 < k → ¬ P (7 * k) := by
    intro k hk
    show ¬ ∀ l < 7 * k, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k)
    intro h
    have hle := h (7 * (k - 1) + 4) (by omega)
    rw [hfb4 (k - 1), hfb0 k] at hle
    omega
  have hnot2 : ∀ k, ¬ P (7 * k + 2) := by
    intro k
    show ¬ ∀ l < 7 * k + 2, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k + 2)
    intro h
    have hle := h (7 * k + 1) (by omega)
    rw [hfb1 k, hfb2 k] at hle
    omega
  have hnot3 : ∀ k, ¬ P (7 * k + 3) := by
    intro k
    show ¬ ∀ l < 7 * k + 3, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k + 3)
    intro h
    have hle := h (7 * k + 1) (by omega)
    rw [hfb1 k, hfb3 k] at hle
    omega
  have hnot5 : ∀ k, ¬ P (7 * k + 5) := by
    intro k
    show ¬ ∀ l < 7 * k + 5, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k + 5)
    intro h
    have hle := h (7 * k + 4) (by omega)
    rw [hfb4 k, hfb5 k] at hle
    omega
  have hnot6 : ∀ k, ¬ P (7 * k + 6) := by
    intro k
    show ¬ ∀ l < 7 * k + 6, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 (7 * k + 6)
    intro h
    have hle := h (7 * k + 4) (by omega)
    rw [hfb4 k, hfb6 k] at hle
    omega
  have hcount : ∀ k, Nat.count P (7 * k + 1) = 2 * k + 1 ∧ Nat.count P (7 * k + 4) = 2 * k + 2 := by
    intro k
    induction k with
    | zero =>
      have hp0 : P 0 := by
        show ∀ l < 0, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 0
        intro l hl; omega
      have hp1 : P 1 := by
        show ∀ l < 1, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 1
        intro l hl
        have hl0 : l = 0 := by omega
        subst hl0
        rw [hf0v, hf1v]; norm_num
      have hn2 : ¬ P 2 := by
        show ¬ ∀ l < 2, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 2
        intro h
        have hle := h 1 (by norm_num)
        rw [hf1v, hf2v] at hle; norm_num at hle
      have hn3 : ¬ P 3 := by
        show ¬ ∀ l < 3, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 3
        intro h
        have hle := h 1 (by norm_num)
        rw [hf1v, hf3v] at hle; norm_num at hle
      have s0 : Nat.count P (0 + 1) = Nat.count P 0 + 1 := by rw [Nat.count_succ]; simp [hp0]
      have s1 : Nat.count P (1 + 1) = Nat.count P 1 + 1 := by rw [Nat.count_succ]; simp [hp1]
      have s2 : Nat.count P (2 + 1) = Nat.count P 2 := by rw [Nat.count_succ]; simp [hn2]
      have s3 : Nat.count P (3 + 1) = Nat.count P 3 := by rw [Nat.count_succ]; simp [hn3]
      constructor
      · have e : 7 * 0 + 1 = 0 + 1 := by norm_num
        rw [e, s0]; simp
      · have e : 7 * 0 + 4 = 3 + 1 := by norm_num
        rw [e, s3, s2, s1, s0]; simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h4 : P (7 * k + 4) := hrec4 k
      have hn5 : ¬ P (7 * k + 5) := hnot5 k
      have hn6 : ¬ P (7 * k + 6) := hnot6 k
      have hn7 : ¬ P (7 * k + 7) := by
        have h := hnot0 (k + 1) (by omega)
        rwa [show 7 * (k + 1) = 7 * k + 7 by ring] at h
      have s4 : Nat.count P ((7 * k + 4) + 1) = Nat.count P (7 * k + 4) + 1 := by rw [Nat.count_succ]; simp [h4]
      have s5 : Nat.count P ((7 * k + 5) + 1) = Nat.count P (7 * k + 5) := by rw [Nat.count_succ]; simp [hn5]
      have s6 : Nat.count P ((7 * k + 6) + 1) = Nat.count P (7 * k + 6) := by rw [Nat.count_succ]; simp [hn6]
      have s7 : Nat.count P ((7 * k + 7) + 1) = Nat.count P (7 * k + 7) := by rw [Nat.count_succ]; simp [hn7]
      have hA : Nat.count P (7 * (k + 1) + 1) = 2 * (k + 1) + 1 := by
        have e : 7 * (k + 1) + 1 = (7 * k + 7) + 1 := by ring
        rw [e, s7, s6, s5, s4, ih2]; ring
      have h8 : P (7 * (k + 1) + 1) := hrec1 (k + 1)
      have hn9 : ¬ P (7 * (k + 1) + 2) := hnot2 (k + 1)
      have hn10 : ¬ P (7 * (k + 1) + 3) := hnot3 (k + 1)
      have t1 : Nat.count P ((7 * (k + 1) + 1) + 1) = Nat.count P (7 * (k + 1) + 1) + 1 := by rw [Nat.count_succ]; simp [h8]
      have t2 : Nat.count P ((7 * (k + 1) + 2) + 1) = Nat.count P (7 * (k + 1) + 2) := by rw [Nat.count_succ]; simp [hn9]
      have t3 : Nat.count P ((7 * (k + 1) + 3) + 1) = Nat.count P (7 * (k + 1) + 3) := by rw [Nat.count_succ]; simp [hn10]
      have hB : Nat.count P (7 * (k + 1) + 4) = 2 * (k + 1) + 2 := by
        have e : 7 * (k + 1) + 4 = (7 * (k + 1) + 3) + 1 := by ring
        rw [e, t3, t2, t1, hA]
      exact ⟨hA, hB⟩
  have hnth_count' : ∀ {m : ℕ}, P m → Nat.nth P (Nat.count P m) = m := by
    intro m hm
    exact Nat.nth_count hm
  have hRHS : ∀ m, A047383 (m + 1) = ⌈(7 * m + 2 : ℚ) / 2⌉ := by
    intro m
    simp [A047383, A047383.P13166064916328592741.a]
  have hcases : n = 0 ∨ (∃ k, n = 2 * k + 1) ∨ (∃ k, n = 2 * k + 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · by_cases hk : n / 2 = 0
      · left; omega
      · right; right; exact ⟨n / 2 - 1, by omega⟩
    · right; left; exact ⟨n / 2, by omega⟩
  rcases hcases with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hp0 : P 0 := by
      show ∀ l < 0, A047383.P10476729078543345648.f1 l < A047383.P10476729078543345648.f1 0
      intro l hl; omega
    have hnth : Nat.nth P 0 = 0 := by
      have h := hnth_count' hp0
      simpa using h
    have ha0 : A047383.P10476729078543345648.a 0 = 1 := by
      simp only [A047383.P10476729078543345648.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hPdef, hnth, hf0v]
    rw [ha0, hRHS 0]
    symm
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  · have hcount_g : Nat.count P (7 * k + 1) = 2 * k + 1 := (hcount k).1
    have hp_g : P (7 * k + 1) := hrec1 k
    have hnth : Nat.nth P (2 * k + 1) = 7 * k + 1 := by
      have h := hnth_count' hp_g
      rwa [hcount_g] at h
    have ha : A047383.P10476729078543345648.a (2 * k + 1) = 7 * k + 5 := by
      simp only [A047383.P10476729078543345648.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hPdef, hnth, hfb1]
    rw [ha, hRHS (2 * k + 1)]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · have hcount_g : Nat.count P (7 * k + 4) = 2 * k + 2 := (hcount k).2
    have hp_g : P (7 * k + 4) := hrec4 k
    have hnth : Nat.nth P (2 * k + 2) = 7 * k + 4 := by
      have h := hnth_count' hp_g
      rwa [hcount_g] at h
    have ha : A047383.P10476729078543345648.a (2 * k + 2) = 7 * k + 8 := by
      simp only [A047383.P10476729078543345648.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hPdef, hnth, hfb4]
    rw [ha, hRHS (2 * k + 2)]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
