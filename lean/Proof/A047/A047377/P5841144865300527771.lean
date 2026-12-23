import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-and(2, n%7)]` -/
theorem A047377.P5841144865300527771.correct : A047377.P5841144865300527771.Spec := by
  intro n
  have hf_def : ∀ k, P5841144865300527771.f1 k =
      (k : ℤ) - (Nat.land 2 (k % 7) : ℤ) := by
    intro k
    simp [P5841144865300527771.f1]
  have hland_good : ∀ k, k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 4 ∨ k % 7 = 5 →
      Nat.land 2 (k % 7) = 0 := by
    intro k hk
    rcases hk with h | h | h | h <;> rw [h] <;> decide
  have hf_eq_good : ∀ k, k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 4 ∨ k % 7 = 5 →
      P5841144865300527771.f1 k = (k : ℤ) := by
    intro k hk
    rw [hf_def k, hland_good k hk]
    simp
  have hf_le : ∀ k, P5841144865300527771.f1 k ≤ (k : ℤ) := by
    intro k
    rw [hf_def k]
    omega
  have hf_bad : ∀ k, k % 7 = 2 ∨ k % 7 = 3 ∨ k % 7 = 6 →
      P5841144865300527771.f1 k = (k : ℤ) - 2 := by
    intro k hk
    have hland : Nat.land 2 (k % 7) = 2 := by
      rcases hk with h | h | h <;> rw [h] <;> decide
    rw [hf_def k, hland]
    norm_num
  have hp_iff : ∀ j, (∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) ↔
      (j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 4 ∨ j % 7 = 5) := by
    intro j
    constructor
    · intro hj
      have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        have hlt := hj (j - 1) (by omega)
        have hmod : (j - 1) % 7 = 1 := by omega
        rw [hf_eq_good (j - 1) (Or.inr (Or.inl hmod)),
          hf_bad j (Or.inl h)] at hlt
        omega
      · exfalso
        have hlt := hj (j - 2) (by omega)
        have hmod : (j - 2) % 7 = 1 := by omega
        rw [hf_eq_good (j - 2) (Or.inr (Or.inl hmod)),
          hf_bad j (Or.inr (Or.inl h))] at hlt
        omega
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso
        have hlt := hj (j - 1) (by omega)
        have hmod : (j - 1) % 7 = 5 := by omega
        rw [hf_eq_good (j - 1) (Or.inr (Or.inr (Or.inr hmod))),
          hf_bad j (Or.inr (Or.inr h))] at hlt
        omega
    · intro hj l hl
      rw [hf_eq_good j hj]
      have hle := hf_le l
      have hl' : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      omega
  have hsucc : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) (m + 1) =
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) m +
        (if (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 4 ∨ m % 7 = 5) then 1 else 0) := by
    intro m
    rw [Nat.count_succ]
    by_cases hgood : (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 4 ∨ m % 7 = 5)
    · have hp : (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m :=
        (hp_iff m).mpr hgood
      rw [if_pos hp, if_pos hgood]
    · have hnotp : ¬ (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m :=
        fun hp => hgood ((hp_iff m).mp hp)
      rw [if_neg hnotp, if_neg hgood]
  have hcounts : ∀ m : ℕ, m % 7 = 0 →
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) (m + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m + 1 ∧
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) (m + 4) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m + 2 ∧
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) (m + 5) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m + 3 ∧
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) (m + 7) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m + 4 := by
    intro m hm
    have c1 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) m + 1 := by
      rw [hsucc m]
      simp [hm]
    have c2 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1) + 1 := by
      rw [hsucc (m + 1)]
      simp [show ((m + 1) % 7 = 0 ∨ (m + 1) % 7 = 1 ∨
        (m + 1) % 7 = 4 ∨ (m + 1) % 7 = 5) by omega]
    have c3 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1) := by
      rw [hsucc (m + 1 + 1)]
      simp [show ¬ ((m + 1 + 1) % 7 = 0 ∨ (m + 1 + 1) % 7 = 1 ∨
        (m + 1 + 1) % 7 = 4 ∨ (m + 1 + 1) % 7 = 5) by omega]
    have c4 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1) := by
      rw [hsucc (m + 1 + 1 + 1)]
      simp [show ¬ ((m + 1 + 1 + 1) % 7 = 0 ∨ (m + 1 + 1 + 1) % 7 = 1 ∨
        (m + 1 + 1 + 1) % 7 = 4 ∨ (m + 1 + 1 + 1) % 7 = 5) by omega]
    have c5 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1 + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1) + 1 := by
      rw [hsucc (m + 1 + 1 + 1 + 1)]
      simp [show ((m + 1 + 1 + 1 + 1) % 7 = 0 ∨
        (m + 1 + 1 + 1 + 1) % 7 = 1 ∨ (m + 1 + 1 + 1 + 1) % 7 = 4 ∨
        (m + 1 + 1 + 1 + 1) % 7 = 5) by omega]
    have c6 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1 + 1 + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1 + 1) + 1 := by
      rw [hsucc (m + 1 + 1 + 1 + 1 + 1)]
      simp [show ((m + 1 + 1 + 1 + 1 + 1) % 7 = 0 ∨
        (m + 1 + 1 + 1 + 1 + 1) % 7 = 1 ∨
        (m + 1 + 1 + 1 + 1 + 1) % 7 = 4 ∨
        (m + 1 + 1 + 1 + 1 + 1) % 7 = 5) by omega]
    have c7 : Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
        Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
          P5841144865300527771.f1 j) (m + 1 + 1 + 1 + 1 + 1 + 1) := by
      rw [hsucc (m + 1 + 1 + 1 + 1 + 1 + 1)]
      simp [show ¬ ((m + 1 + 1 + 1 + 1 + 1 + 1) % 7 = 0 ∨
        (m + 1 + 1 + 1 + 1 + 1 + 1) % 7 = 1 ∨
        (m + 1 + 1 + 1 + 1 + 1 + 1) % 7 = 4 ∨
        (m + 1 + 1 + 1 + 1 + 1 + 1) % 7 = 5) by omega]
    refine ⟨c1, ?_, ?_, ?_⟩
    · rw [show m + 4 = m + 1 + 1 + 1 + 1 by omega]
      omega
    · rw [show m + 5 = m + 1 + 1 + 1 + 1 + 1 by omega]
      omega
    · rw [show m + 7 = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      omega
  have hcount_q : ∀ q : ℕ,
      Nat.count (fun j => ∀ l < j, P5841144865300527771.f1 l <
        P5841144865300527771.f1 j) (7 * q) = 4 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h7 := (hcounts (7 * q) (by omega)).2.2.2
      rw [show 7 * (q + 1) = 7 * q + 7 by ring, h7, ih]
      omega
  have hrhs : A047377 (n + 1) = (n + 1 : ℤ) + ⌊(n : ℚ) / 2⌋ +
      ⌊((n : ℤ) - 2 : ℚ) / 4⌋ := by
    simp [A047377, A047377.P13747638712742402340.a]
  have hr_cases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    omega
  rcases hr_cases with hr | hr | hr | hr
  · set q := n / 4 with hq_def
    have hn_eq : n = 4 * q + 0 := by omega
    have hJmod : (7 * q) % 7 = 0 := by omega
    have hpJ : ∀ l < 7 * q, P5841144865300527771.f1 l <
        P5841144865300527771.f1 (7 * q) :=
      (hp_iff (7 * q)).mpr (Or.inl hJmod)
    have hcount_eq : Nat.count (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j)
        (7 * q) = n := by
      rw [hcount_q]
      omega
    have hnth_eq : Nat.nth (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j) n =
        7 * q := by
      have h : Nat.nth (fun j => ∀ l < j,
          P5841144865300527771.f1 l < P5841144865300527771.f1 j)
          (Nat.count (fun j => ∀ l < j,
            P5841144865300527771.f1 l < P5841144865300527771.f1 j)
            (7 * q)) = 7 * q := Nat.nth_count hpJ
      rw [hcount_eq] at h
      exact h
    have ha_val : P5841144865300527771.a n =
        ((7 * q : ℕ) : ℤ) := by
      simp only [P5841144865300527771.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth_eq]
      exact hf_eq_good (7 * q) (Or.inl hJmod)
    have hnQ : (n : ℚ) = 4 * (q : ℚ) + 0 := by
      exact_mod_cast hn_eq
    have hf2 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) := by
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    have hf4 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) - 1 := by
      push_cast
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    rw [ha_val, hrhs, hf2, hf4]
    have hn_cast : (n : ℤ) = 4 * (q : ℤ) + 0 := by
      exact_mod_cast hn_eq
    rw [hn_cast]
    push_cast
    ring
  · set q := n / 4 with hq_def
    have hn_eq : n = 4 * q + 1 := by omega
    have hJmod : (7 * q + 1) % 7 = 1 := by omega
    have hpJ : ∀ l < 7 * q + 1, P5841144865300527771.f1 l <
        P5841144865300527771.f1 (7 * q + 1) :=
      (hp_iff (7 * q + 1)).mpr (Or.inr (Or.inl hJmod))
    have hcount_eq : Nat.count (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j)
        (7 * q + 1) = n := by
      have h1 := (hcounts (7 * q) (by omega)).1
      rw [hcount_q] at h1
      omega
    have hnth_eq : Nat.nth (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j) n =
        7 * q + 1 := by
      have h : Nat.nth (fun j => ∀ l < j,
          P5841144865300527771.f1 l < P5841144865300527771.f1 j)
          (Nat.count (fun j => ∀ l < j,
            P5841144865300527771.f1 l < P5841144865300527771.f1 j)
            (7 * q + 1)) = 7 * q + 1 := Nat.nth_count hpJ
      rw [hcount_eq] at h
      exact h
    have ha_val : P5841144865300527771.a n =
        ((7 * q + 1 : ℕ) : ℤ) := by
      simp only [P5841144865300527771.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth_eq]
      exact hf_eq_good (7 * q + 1) (Or.inr (Or.inl hJmod))
    have hnQ : (n : ℚ) = 4 * (q : ℚ) + 1 := by
      exact_mod_cast hn_eq
    have hf2 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) := by
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    have hf4 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) - 1 := by
      push_cast
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    rw [ha_val, hrhs, hf2, hf4]
    have hn_cast : (n : ℤ) = 4 * (q : ℤ) + 1 := by
      exact_mod_cast hn_eq
    rw [hn_cast]
    push_cast
    ring
  · set q := n / 4 with hq_def
    have hn_eq : n = 4 * q + 2 := by omega
    have hJmod : (7 * q + 4) % 7 = 4 := by omega
    have hpJ : ∀ l < 7 * q + 4, P5841144865300527771.f1 l <
        P5841144865300527771.f1 (7 * q + 4) :=
      (hp_iff (7 * q + 4)).mpr
        (Or.inr (Or.inr (Or.inl hJmod)))
    have hcount_eq : Nat.count (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j)
        (7 * q + 4) = n := by
      have h1 := (hcounts (7 * q) (by omega)).2.1
      rw [hcount_q] at h1
      omega
    have hnth_eq : Nat.nth (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j) n =
        7 * q + 4 := by
      have h : Nat.nth (fun j => ∀ l < j,
          P5841144865300527771.f1 l < P5841144865300527771.f1 j)
          (Nat.count (fun j => ∀ l < j,
            P5841144865300527771.f1 l < P5841144865300527771.f1 j)
            (7 * q + 4)) = 7 * q + 4 := Nat.nth_count hpJ
      rw [hcount_eq] at h
      exact h
    have ha_val : P5841144865300527771.a n =
        ((7 * q + 4 : ℕ) : ℤ) := by
      simp only [P5841144865300527771.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth_eq]
      exact hf_eq_good (7 * q + 4)
        (Or.inr (Or.inr (Or.inl hJmod)))
    have hnQ : (n : ℚ) = 4 * (q : ℚ) + 2 := by
      exact_mod_cast hn_eq
    have hf2 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    have hf4 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) := by
      push_cast
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    rw [ha_val, hrhs, hf2, hf4]
    have hn_cast : (n : ℤ) = 4 * (q : ℤ) + 2 := by
      exact_mod_cast hn_eq
    rw [hn_cast]
    push_cast
    ring
  · set q := n / 4 with hq_def
    have hn_eq : n = 4 * q + 3 := by omega
    have hJmod : (7 * q + 5) % 7 = 5 := by omega
    have hpJ : ∀ l < 7 * q + 5, P5841144865300527771.f1 l <
        P5841144865300527771.f1 (7 * q + 5) :=
      (hp_iff (7 * q + 5)).mpr
        (Or.inr (Or.inr (Or.inr hJmod)))
    have hcount_eq : Nat.count (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j)
        (7 * q + 5) = n := by
      have h1 := (hcounts (7 * q) (by omega)).2.2.1
      rw [hcount_q] at h1
      omega
    have hnth_eq : Nat.nth (fun j => ∀ l < j,
        P5841144865300527771.f1 l < P5841144865300527771.f1 j) n =
        7 * q + 5 := by
      have h : Nat.nth (fun j => ∀ l < j,
          P5841144865300527771.f1 l < P5841144865300527771.f1 j)
          (Nat.count (fun j => ∀ l < j,
            P5841144865300527771.f1 l < P5841144865300527771.f1 j)
            (7 * q + 5)) = 7 * q + 5 := Nat.nth_count hpJ
      rw [hcount_eq] at h
      exact h
    have ha_val : P5841144865300527771.a n =
        ((7 * q + 5 : ℕ) : ℤ) := by
      simp only [P5841144865300527771.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth_eq]
      exact hf_eq_good (7 * q + 5)
        (Or.inr (Or.inr (Or.inr hJmod)))
    have hnQ : (n : ℚ) = 4 * (q : ℚ) + 3 := by
      exact_mod_cast hn_eq
    have hf2 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    have hf4 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) := by
      push_cast
      rw [Int.floor_eq_iff, hnQ]
      constructor <;> push_cast <;> ring_nf <;> linarith
    rw [ha_val, hrhs, hf2, hf4]
    have hn_cast : (n : ℤ) = 4 * (q : ℤ) + 3 := by
      exact_mod_cast hn_eq
    rw [hn_cast]
    push_cast
    ring
