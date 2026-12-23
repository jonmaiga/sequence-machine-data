import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-4))²]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047338.P14380067359914142241.correct : A047338.P14380067359914142241.Spec := by
  intro n
  have hlen : ([1, 1, 1, 1, 4] : List ℤ).length = 5 := rfl
  have hf0 : P14380067359914142241.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 0) (by norm_num)
    simpa [P14380067359914142241.f1] using h
  have hf1 : P14380067359914142241.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 1) (by norm_num)
    simpa [P14380067359914142241.f1] using h
  have hf2 : P14380067359914142241.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 2) (by norm_num)
    simpa [P14380067359914142241.f1] using h
  have hf3 : P14380067359914142241.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 3) (by norm_num)
    simpa [P14380067359914142241.f1] using h
  have hf4 : P14380067359914142241.f1 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 4) (by norm_num)
    simpa [P14380067359914142241.f1] using h
  have hf_rec : ∀ k, 5 ≤ k →
      P14380067359914142241.f1 k = (2 - P14380067359914142241.f1 (k - 4)) ^ 2 := by
    intro k hk
    have hlt : k - 4 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := k) (by omega)
    simpa [P14380067359914142241.f1, hlt] using h
  have hf_formula : ∀ n, P14380067359914142241.f1 n =
      if n % 4 = 0 ∧ n ≠ 0 then 4 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hn5 : 5 ≤ n := by omega
        have hmod : (n - 4) % 4 = n % 4 := by omega
        rw [hf_rec n hn5, ih (n - 4) (by omega)]
        by_cases hcond : n % 4 = 0 ∧ n ≠ 0
        · have hcond' : (n - 4) % 4 = 0 ∧ n - 4 ≠ 0 :=
            ⟨by rw [hmod]; exact hcond.1, by omega⟩
          rw [if_pos hcond', if_pos hcond]; norm_num
        · have hcond' : ¬ ((n - 4) % 4 = 0 ∧ n - 4 ≠ 0) := by
            intro hc
            apply hcond
            constructor
            · rw [← hmod]; exact hc.1
            · omega
          rw [if_neg hcond', if_neg hcond]; norm_num
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    intro n
    have h1 : ((n / 4 : ℕ) : ℚ) ≤ (n : ℚ) / 4 := by
      have h : n / 4 * 4 ≤ n := Nat.div_mul_le_self n 4
      have hcast : ((n / 4 * 4 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
      push_cast at hcast
      linarith
    have h2 : (n : ℚ) / 4 < ((n / 4 : ℕ) : ℚ) + 1 := by
      have h : n < (n / 4 + 1) * 4 := by omega
      have hcast : (n : ℚ) < (((n / 4 + 1) * 4 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hcast
      linarith
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨h1, h2⟩
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), P14380067359914142241.f1 j =
      (n + 1 : ℤ) + 3 * ((n / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf_formula (n + 1)]
      by_cases hcond : (n + 1) % 4 = 0
      · have hdiv : (n + 1) / 4 = n / 4 + 1 := by omega
        rw [if_pos ⟨hcond, by omega⟩, hdiv]; push_cast; ring
      · have hdiv : (n + 1) / 4 = n / 4 := by omega
        have hneg : ¬ ((n + 1) % 4 = 0 ∧ n + 1 ≠ 0) := by
          intro hc; exact hcond hc.1
        rw [if_neg hneg, hdiv]; push_cast; ring
  simp only [P14380067359914142241.a, A047338,
    A047338.P6849355561173755493.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum n, hfloor n]
