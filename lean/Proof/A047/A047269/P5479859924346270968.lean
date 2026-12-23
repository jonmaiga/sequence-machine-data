import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=1` -/
theorem A047269.P5479859924346270968.correct : A047269.P5479859924346270968.Spec := by
  intro n
  have hf0 : P5479859924346270968.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P5479859924346270968.f1] using h
  have hf1 : P5479859924346270968.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P5479859924346270968.f1] using h
  have hf2 : P5479859924346270968.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P5479859924346270968.f1] using h
  have hf3 : P5479859924346270968.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P5479859924346270968.f1] using h
  have hf4 : P5479859924346270968.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P5479859924346270968.f1] using h
  have hdr1 : SequenceMachineLib.digitalRoot ((1 : ℕ) : ℤ) = 1 := by
    norm_num [SequenceMachineLib.digitalRoot]
  have hdr3 : SequenceMachineLib.digitalRoot ((3 : ℕ) : ℤ) = 3 := by
    norm_num [SequenceMachineLib.digitalRoot]
  have hFrec : ∀ k, 5 ≤ k → P5479859924346270968.f1 k = SequenceMachineLib.digitalRoot (P5479859924346270968.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 1, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P5479859924346270968.f1, hlt] using h
  have hFform : ∀ k, P5479859924346270968.f1 k = if k % 4 = 3 then 3 else if k = 0 then 0 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, ih']
        have hk4_0 : k - 4 ≠ 0 := by omega
        by_cases h1 : (k - 4) % 4 = 3
        · have hk1 : k % 4 = 3 := by omega
          simp [h1, hk1]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk1 : k % 4 ≠ 3 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [h1, hk1, hk4_0, hk0]
          norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P5479859924346270968.a n = ∑ j ∈ Finset.range (n + 1), P5479859924346270968.f1 j := by
    intro n
    simp [P5479859924346270968.a]
  have hAstep : ∀ n, 1 ≤ n → (P5479859924346270968.a n : ℤ) = (P5479859924346270968.a (n - 1) : ℤ) + (P5479859924346270968.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hfloor : ∀ m : ℕ, ⌊((m : ℚ) + 1) / 4⌋ = (((m + 1) / 4 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : 4 * ((m + 1) / 4) ≤ m + 1 := by omega
      have h1q : (4 : ℚ) * (((m + 1) / 4 : ℕ) : ℚ) ≤ (m : ℚ) + 1 := by
        exact_mod_cast h1
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      simp only [Int.cast_natCast]
      linarith
    · have h2 : m + 1 < 4 * ((m + 1) / 4) + 4 := by omega
      have h2q : (m : ℚ) + 1 < 4 * (((m + 1) / 4 : ℕ) : ℚ) + 4 := by
        exact_mod_cast h2
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      simp only [Int.cast_natCast]
      linarith
  have hBform : ∀ m : ℕ, A047269 (m + 1) = (m : ℤ) + 2 * (((m + 1) / 4 : ℕ) : ℤ) := by
    intro m
    simp only [A047269, Nat.add_sub_cancel, A047269.P17480727104788875.a, SequenceMachineLib.memo_apply, Nat.cast_add, Nat.cast_one, hfloor m]
  have hA0 : (P5479859924346270968.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  induction n with
  | zero =>
    rw [hA0, hBform 0]
    norm_num
  | succ n ih =>
    have hstep : (P5479859924346270968.a (n + 1) : ℤ) = (P5479859924346270968.a n : ℤ) + (P5479859924346270968.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    rw [hstep, ih, hBform (n + 1), hBform n, hFform (n + 1)]
    by_cases hmod : (n + 1) % 4 = 3
    · have hdiv : (n + 1 + 1) / 4 = (n + 1) / 4 + 1 := by omega
      simp [hmod, hdiv] <;> push_cast <;> ring
    · have hdiv : (n + 1 + 1) / 4 = (n + 1) / 4 := by omega
      have hn0 : n + 1 ≠ 0 := by omega
      simp [hmod, hn0, hdiv] <;> push_cast <;> ring
