import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(2, n)-2]+n` -/
theorem A047238.P6022776123838543097.correct : A047238.P6022776123838543097.Spec := by
  have ht0 : ∀ n : ℕ, Nat.testBit n 0 = Nat.testBit (n % 2) 0 := by
    intro n
    have h := Nat.testBit_mod_two_pow n 1 0
    simpa using h.symm
  have ht1 : ∀ n : ℕ, Nat.testBit n 1 = Nat.testBit (n % 4) 1 := by
    intro n
    have h := Nat.testBit_mod_two_pow n 2 1
    simpa using h.symm
  have hlor_low : ∀ j : ℕ, j % 4 < 2 → Nat.lor 2 j = j + 2 := by
    intro j hj
    apply Nat.eq_of_testBit_eq
    intro i
    show ((2 ||| j).testBit i) = (j + 2).testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      have h2 : Nat.testBit 2 0 = false := by decide
      have hm : (j + 2) % 2 = j % 2 := by omega
      simp only [h2, Bool.false_or, ht0 j, ht0 (j + 2), hm]
    · by_cases hi1 : i = 1
      · subst hi1
        have h2 : Nat.testBit 2 1 = true := by decide
        have hm : (j + 2) % 4 = j % 4 + 2 := by omega
        have hjcases : j % 4 = 0 ∨ j % 4 = 1 := by omega
        simp only [h2, Bool.true_or, ht1 (j + 2), hm]
        rcases hjcases with h | h <;> rw [h] <;> decide
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
        have h2 : Nat.testBit 2 (i' + 2) = false := by
          have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i' + 2) (by omega)
          simpa using hh
        have hdiv : (j + 2) / 4 = j / 4 := by omega
        have ht2 : ∀ n : ℕ, Nat.testBit n (i' + 2) = Nat.testBit (n / 4) i' := by
          intro n
          have e1 : i' + 2 = (i' + 1) + 1 := by omega
          rw [e1, Nat.testBit_succ, Nat.testBit_succ, Nat.div_div_eq_div_mul]
        simp only [h2, Bool.false_or, ht2 j, ht2 (j + 2), hdiv]
  have hlor_high : ∀ j : ℕ, 2 ≤ j % 4 → Nat.lor 2 j = j := by
    intro j hj
    apply Nat.eq_of_testBit_eq
    intro i
    show ((2 ||| j).testBit i) = j.testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      have h2 : Nat.testBit 2 0 = false := by decide
      simp only [h2, Bool.false_or]
    · by_cases hi1 : i = 1
      · subst hi1
        have h2 : Nat.testBit 2 1 = true := by decide
        have hjcases : j % 4 = 2 ∨ j % 4 = 3 := by omega
        simp only [h2, Bool.true_or, ht1 j]
        rcases hjcases with h | h <;> rw [h] <;> decide
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
        have h2 : Nat.testBit 2 (i' + 2) = false := by
          have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i' + 2) (by omega)
          simpa using hh
        simp only [h2, Bool.false_or]
  have hf_low : ∀ j : ℕ, j % 4 < 2 → P6022776123838543097.f1 j = (j : ℤ) := by
    intro j hj
    simp only [P6022776123838543097.f1, SequenceMachineLib.memo_apply, hlor_low j hj]
    push_cast
    ring
  have hf_high : ∀ j : ℕ, 2 ≤ j % 4 → P6022776123838543097.f1 j = (j : ℤ) - 2 := by
    intro j hj
    simp only [P6022776123838543097.f1, SequenceMachineLib.memo_apply, hlor_high j hj]
  have hf_le : ∀ j : ℕ, P6022776123838543097.f1 j ≤ (j : ℤ) := by
    intro j
    by_cases hj : j % 4 < 2
    · rw [hf_low j hj]
    · have hge : 2 ≤ j % 4 := by omega
      rw [hf_high j hge]
      omega
  have hrec : ∀ j : ℕ, (∀ l < j, P6022776123838543097.f1 l < P6022776123838543097.f1 j) ↔
      (j % 4 = 0 ∨ j % 4 = 1) := by
    intro j
    constructor
    · intro hj
      by_contra hc
      have hge : 2 ≤ j % 4 := by omega
      have hj2 : 2 ≤ j := by omega
      have hlt := hj (j - 2) (by omega)
      have hmod : (j - 2) % 4 < 2 := by omega
      rw [hf_low (j - 2) hmod, hf_high j hge] at hlt
      omega
    · intro hj l hl
      rw [hf_low j (by omega)]
      have hle := hf_le l
      omega
  have hnth_pred_q : ∀ n : ℕ,
      Nat.nth (fun j => ∀ l < j, P6022776123838543097.f1 l < P6022776123838543097.f1 j) n =
      Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) n := by
    intro n
    congr 1
    funext j
    exact propext (hrec j)
  have count_succ_true : ∀ {p : ℕ → Prop} [DecidablePred p] {m : ℕ}, p m →
      Nat.count p (m + 1) = Nat.count p m + 1 := by
    intro p _ m hm
    simp [Nat.count_succ, hm]
  have count_succ_false : ∀ {p : ℕ → Prop} [DecidablePred p] {m : ℕ}, ¬ p m →
      Nat.count p (m + 1) = Nat.count p m := by
    intro p _ m hm
    simp [Nat.count_succ, hm]
  have hcount : ∀ k : ℕ,
      Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k) = 2 * k ∧
      Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1) = 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      constructor <;> decide
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hq0 : (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k) := by
        show (4 * k) % 4 = 0 ∨ (4 * k) % 4 = 1
        left
        omega
      have hq1 : (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1) := by
        show (4 * k + 1) % 4 = 0 ∨ (4 * k + 1) % 4 = 1
        right
        omega
      have hq2 : ¬ (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 2) := by
        show ¬ ((4 * k + 2) % 4 = 0 ∨ (4 * k + 2) % 4 = 1)
        omega
      have hq3 : ¬ (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 3) := by
        show ¬ ((4 * k + 3) % 4 = 0 ∨ (4 * k + 3) % 4 = 1)
        omega
      have s0 : Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1) =
          Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k) + 1 :=
        count_succ_true hq0
      have s1 : Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 2) =
          Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1) + 1 :=
        count_succ_true hq1
      have s2 : Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 3) =
          Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 2) :=
        count_succ_false hq2
      have s3 : Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 4) =
          Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 3) :=
        count_succ_false hq3
      have hc4 : Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 4) = 2 * k + 2 := by
        omega
      constructor
      · have e : 4 * (k + 1) = 4 * k + 4 := by ring
        rw [e]
        omega
      · have hq4 : (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 4) := by
          show (4 * k + 4) % 4 = 0 ∨ (4 * k + 4) % 4 = 1
          left
          omega
        have s4 : Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 5) =
            Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 4) + 1 :=
          count_succ_true hq4
        have e2 : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        rw [e2]
        omega
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (2 * k) = 4 * k := by
    intro k
    have hq : (4 * k) % 4 = 0 ∨ (4 * k) % 4 = 1 := by
      left
      omega
    have h : Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1)
        (Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k)) = 4 * k :=
      Nat.nth_count hq
    rw [(hcount k).1] at h
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (2 * k + 1) = 4 * k + 1 := by
    intro k
    have hq : (4 * k + 1) % 4 = 0 ∨ (4 * k + 1) % 4 = 1 := by
      right
      omega
    have h : Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1)
        (Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1)) = 4 * k + 1 :=
      Nat.nth_count hq
    rw [(hcount k).2] at h
    exact h
  have hR : ∀ n : ℕ, A047238 (n + 1) = 2 * ⌊(3 * (n : ℚ)) / 2⌋ := by
    intro n
    simp only [A047238, P14260397073045125418.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
  have hfloor_even : ∀ k : ℕ, ⌊3 * ((2 * k : ℕ) : ℚ) / 2⌋ = 3 * (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
    push_cast
    constructor <;> linarith
  have hfloor_odd : ∀ k : ℕ, ⌊3 * ((2 * k + 1 : ℕ) : ℚ) / 2⌋ = 3 * (k : ℤ) + 1 := by
    intro k
    rw [Int.floor_eq_iff]
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
    push_cast
    constructor <;> linarith
  intro n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [hR (2 * k), hfloor_even k]
    have hf4k : P6022776123838543097.f1 (4 * k) = ((4 * k : ℕ) : ℤ) :=
      hf_low (4 * k) (by omega)
    simp only [P6022776123838543097.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth_pred_q (2 * k), hnth_even k, hf4k]
    push_cast
    ring
  · rw [hR (2 * k + 1), hfloor_odd k]
    have hf4k1 : P6022776123838543097.f1 (4 * k + 1) = ((4 * k + 1 : ℕ) : ℤ) :=
      hf_low (4 * k + 1) (by omega)
    simp only [P6022776123838543097.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth_pred_q (2 * k + 1), hnth_odd k, hf4k1]
    push_cast
    ring
