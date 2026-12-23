import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4` -/
theorem A047245.P3031521047843544252.correct : A047245.P3031521047843544252.Spec := by
  intro n
  have hf0 : P3031521047843544252.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P3031521047843544252.f1] using h
  have hf1 : P3031521047843544252.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P3031521047843544252.f1] using h
  have hf2 : P3031521047843544252.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P3031521047843544252.f1] using h
  have hf3 : P3031521047843544252.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P3031521047843544252.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P3031521047843544252.f1 k = SequenceMachineLib.digitalRoot (P3031521047843544252.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 1, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P3031521047843544252.f1, hlt] using h
  have hFform : ∀ k, P3031521047843544252.f1 k = if k % 3 = 0 then (if k = 0 then 1 else 4) else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h1 : (k - 3) % 3 = 0
        · have hk1 : k % 3 = 0 := by omega
          have hne : k - 3 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [h1, hk1, hne, hk0]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk1 : k % 3 ≠ 0 := by omega
          simp [h1, hk1]
          norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P3031521047843544252.a n = ∑ j ∈ Finset.range (n + 1), P3031521047843544252.f1 j := by
    intro n
    simp [P3031521047843544252.a]
  have hAstep : ∀ n, 1 ≤ n → (P3031521047843544252.a n : ℤ) = (P3031521047843544252.a (n - 1) : ℤ) + (P3031521047843544252.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = (((m / 3 : ℕ) : ℤ)) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : 3 * (m / 3) ≤ m := by omega
    have h2 : m < 3 * (m / 3 + 1) := by omega
    have h1q : (3 : ℚ) * ((((m / 3 : ℕ) : ℤ) : ℚ)) ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < 3 * ((((m / 3 : ℕ) : ℤ) : ℚ) + 1) := by exact_mod_cast h2
    constructor <;> linarith
  have hBform : ∀ m : ℕ, A047245 (m + 1) = 3 * (((m / 3 : ℕ) : ℤ)) + ((m : ℤ) + 1) := by
    intro m
    simp only [A047245, Nat.add_sub_cancel, A047245.P17271376881862961864.a, SequenceMachineLib.memo_apply, Nat.cast_add, Nat.cast_one, hfloor m]
  have hA0 : (P3031521047843544252.a 0 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  induction n with
  | zero =>
    rw [hA0, hBform 0]
    norm_num
  | succ n ih =>
    have hstep : (P3031521047843544252.a (n + 1) : ℤ) = (P3031521047843544252.a n : ℤ) + (P3031521047843544252.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    rw [hstep, ih, hBform (n + 1), hBform n, hFform (n + 1)]
    by_cases hmod : (n + 1) % 3 = 0
    · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
      have hne : n + 1 ≠ 0 := by omega
      simp [hmod, hne, hdiv] <;> push_cast <;> ring
    · have hdiv : (n + 1) / 3 = n / 3 := by omega
      simp [hmod, hdiv] <;> push_cast <;> ring
