import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[∑[4-gcd(2, n)]]]+n` -/
theorem A047367.P14084960092850042934.correct : A047367.P14084960092850042934.Spec := by
  have hgcd_even : ∀ k : ℕ, Nat.gcd 2 (2 * k) = 2 := by
    intro k
    rw [Nat.gcd_rec]
    have h : (2 * k) % 2 = 0 := by omega
    rw [h]
    exact Nat.gcd_zero_left 2
  have hgcd_odd : ∀ k : ℕ, Nat.gcd 2 (2 * k + 1) = 1 := by
    intro k
    rw [Nat.gcd_rec]
    have h : (2 * k + 1) % 2 = 1 := by omega
    rw [h]
    exact Nat.gcd_one_left 2
  have hf3e : ∀ k : ℕ, P14084960092850042934.f3 (2 * k) = 2 := by
    intro k
    simp only [P14084960092850042934.f3, SequenceMachineLib.memo_apply, hgcd_even k]
    norm_num
  have hf3o : ∀ k : ℕ, P14084960092850042934.f3 (2 * k + 1) = 3 := by
    intro k
    simp only [P14084960092850042934.f3, SequenceMachineLib.memo_apply, hgcd_odd k]
    norm_num
  have hf2succ : ∀ m : ℕ, P14084960092850042934.f2 (m + 1) =
      P14084960092850042934.f2 m + P14084960092850042934.f3 (m + 1) := by
    intro m
    simp only [P14084960092850042934.f2, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf30 : P14084960092850042934.f3 0 = 2 := by simpa using hf3e 0
  have hf31 : P14084960092850042934.f3 1 = 3 := by simpa using hf3o 0
  have hf20 : P14084960092850042934.f2 0 = 2 := by
    have e : P14084960092850042934.f2 0 = P14084960092850042934.f3 0 := by
      simp [P14084960092850042934.f2]
    rw [e, hf30]
  have hf21 : P14084960092850042934.f2 1 = 5 := by
    simpa [hf20, hf31] using hf2succ 0
  have hf2pair : ∀ k : ℕ, P14084960092850042934.f2 (2 * k) = 5 * (k : ℤ) + 2 ∧
      P14084960092850042934.f2 (2 * k + 1) = 5 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hf20
      · simpa using hf21
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hfirst : P14084960092850042934.f2 (2 * (k + 1)) =
          5 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        rw [e1, hf2succ (2 * k + 1), ih2, ← e1, hf3e (k + 1)]
        push_cast
        ring
      refine ⟨hfirst, ?_⟩
      rw [hf2succ (2 * (k + 1)), hfirst, hf3o (k + 1)]
      push_cast
      ring
  have hf1char : ∀ m : ℕ, (∃ j : ℕ, P14084960092850042934.f2 j = (m : ℤ)) ↔
      (m % 5 = 2 ∨ (m % 5 = 0 ∧ m ≠ 0)) := by
    intro m
    constructor
    · rintro ⟨j, hj⟩
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hjmod | hjmod
      · have hj_eq : j = 2 * (j / 2) := by omega
        rw [hj_eq, (hf2pair (j / 2)).1] at hj
        left
        omega
      · have hj_eq : j = 2 * (j / 2) + 1 := by omega
        rw [hj_eq, (hf2pair (j / 2)).2] at hj
        right
        omega
    · intro hm
      rcases hm with hm | hm
      · refine ⟨2 * (m / 5), ?_⟩
        rw [(hf2pair (m / 5)).1]
        omega
      · obtain ⟨hm0, hmne⟩ := hm
        refine ⟨2 * ((m / 5) - 1) + 1, ?_⟩
        rw [(hf2pair ((m / 5) - 1)).2]
        omega
  have hf1_one : ∀ m : ℕ, (m % 5 = 2 ∨ (m % 5 = 0 ∧ m ≠ 0)) →
      P14084960092850042934.f1 m = 1 := by
    intro m hm
    simp [P14084960092850042934.f1, (hf1char m).mpr hm]
  have hf1_zero : ∀ m : ℕ, ¬(m % 5 = 2 ∨ (m % 5 = 0 ∧ m ≠ 0)) →
      P14084960092850042934.f1 m = 0 := by
    intro m hm
    have hnex : ¬∃ j : ℕ, P14084960092850042934.f2 j = (m : ℤ) :=
      fun hj => hm ((hf1char m).mp hj)
    simp [P14084960092850042934.f1, hnex]
  have ha_succ : ∀ m : ℕ, (P14084960092850042934.a (m + 1) : ℤ) =
      (P14084960092850042934.a m : ℤ) + 1 + (P14084960092850042934.f1 (m + 1) : ℤ) := by
    intro m
    have hnat : P14084960092850042934.a (m + 1) =
        P14084960092850042934.a m + 1 + P14084960092850042934.f1 (m + 1) := by
      simp only [P14084960092850042934.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ]
      ring
    rw [hnat]
    push_cast
    ring
  have key : ∀ m : ℕ, (P14084960092850042934.a m : ℤ) = (((7 * m + 1) / 5 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have hf10 : P14084960092850042934.f1 0 = 0 := hf1_zero 0 (by omega)
      have ha0 : P14084960092850042934.a 0 = 0 := by
        simp [P14084960092850042934.a, hf10]
      rw [ha0]
    | succ m IH =>
      have hr : (m + 1) % 5 = 0 ∨ (m + 1) % 5 = 1 ∨ (m + 1) % 5 = 2 ∨
          (m + 1) % 5 = 3 ∨ (m + 1) % 5 = 4 := by omega
      obtain h | h | h | h | h := hr
      · have hf : P14084960092850042934.f1 (m + 1) = 1 :=
          hf1_one (m + 1) (Or.inr ⟨h, by omega⟩)
        rw [ha_succ m, IH, hf]
        have hn : (7 * (m + 1) + 1) / 5 = (7 * m + 1) / 5 + 2 := by omega
        rw [hn]
        push_cast
        ring
      · have hf : P14084960092850042934.f1 (m + 1) = 0 :=
          hf1_zero (m + 1) (by omega)
        rw [ha_succ m, IH, hf]
        have hn : (7 * (m + 1) + 1) / 5 = (7 * m + 1) / 5 + 1 := by omega
        rw [hn]
        push_cast
        ring
      · have hf : P14084960092850042934.f1 (m + 1) = 1 :=
          hf1_one (m + 1) (Or.inl h)
        rw [ha_succ m, IH, hf]
        have hn : (7 * (m + 1) + 1) / 5 = (7 * m + 1) / 5 + 2 := by omega
        rw [hn]
        push_cast
        ring
      · have hf : P14084960092850042934.f1 (m + 1) = 0 :=
          hf1_zero (m + 1) (by omega)
        rw [ha_succ m, IH, hf]
        have hn : (7 * (m + 1) + 1) / 5 = (7 * m + 1) / 5 + 1 := by omega
        rw [hn]
        push_cast
        ring
      · have hf : P14084960092850042934.f1 (m + 1) = 0 :=
          hf1_zero (m + 1) (by omega)
        rw [ha_succ m, IH, hf]
        have hn : (7 * (m + 1) + 1) / 5 = (7 * m + 1) / 5 + 1 := by omega
        rw [hn]
        push_cast
        ring
  have hfloor : ∀ n : ℕ, A047367 (n + 1) = (((7 * n + 1) / 5 : ℕ) : ℤ) := by
    intro n
    simp only [A047367, P229363764808022562.a, SequenceMachineLib.memo_apply]
    show ⌊(7 * (n : ℚ) + 1) / 5⌋ = (((7 * n + 1) / 5 : ℕ) : ℤ)
    rw [Int.floor_eq_iff]
    have hd1 : 5 * ((7 * n + 1) / 5) ≤ 7 * n + 1 := by omega
    have hd2 : 7 * n + 1 < 5 * ((7 * n + 1) / 5 + 1) := by omega
    have h1 : (5 : ℚ) * (((7 * n + 1) / 5 : ℕ) : ℚ) ≤ 7 * (n : ℚ) + 1 := by
      exact_mod_cast hd1
    have h2 : 7 * (n : ℚ) + 1 < (5 : ℚ) * ((((7 * n + 1) / 5 : ℕ) : ℚ) + 1) := by
      exact_mod_cast hd2
    constructor
    · have hgoal : (((7 * n + 1) / 5 : ℕ) : ℚ) ≤ (7 * (n : ℚ) + 1) / 5 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
        linarith
      push_cast
      exact hgoal
    · have hgoal : (7 * (n : ℚ) + 1) / 5 < (((7 * n + 1) / 5 : ℕ) : ℚ) + 1 := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
        linarith
      push_cast
      exact hgoal
  intro n
  rw [key n, hfloor n]
