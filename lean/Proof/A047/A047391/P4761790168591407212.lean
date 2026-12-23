import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047391.P4761790168591407212.correct : A047391.P4761790168591407212.Spec := by
  intro n
  show (P4761790168591407212.a n : ℤ) = P4342711291905320168.a n
  have hdiv4 : ∀ m : ℕ, (4 * m + 3) / 3 = m + m / 3 + 1 := by
    intro m
    have h1 : 4 * m + 3 = m + 3 * (m + 1) := by ring
    have h3 : (m + 3 * (m + 1)) / 3 = m / 3 + (m + 1) :=
      Nat.add_mul_div_left m (m + 1) (by norm_num)
    rw [h1, h3]
    omega
  have hf0 : P4761790168591407212.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P4761790168591407212.f1] using h
  have hf1 : P4761790168591407212.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P4761790168591407212.f1] using h
  have hf2 : P4761790168591407212.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P4761790168591407212.f1] using h
  have hf3 : P4761790168591407212.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P4761790168591407212.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P4761790168591407212.f1 k = SequenceMachineLib.digitalRoot (P4761790168591407212.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 2, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P4761790168591407212.f1, hlt] using h
  have hFform : ∀ k, P4761790168591407212.f1 k = if k % 3 = 0 then (if k = 0 then 1 else 3) else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h0 : (k - 3) % 3 = 0
        · have hk0 : k % 3 = 0 := by omega
          have hk3ne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk0 : k % 3 ≠ 0 := by omega
          simp [h0, hk0]
          norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P4761790168591407212.a n = ∑ j ∈ Finset.range (n + 1), P4761790168591407212.f1 j := by
    intro n
    simp [P4761790168591407212.a]
  have hAstep : ∀ n, 1 ≤ n → (P4761790168591407212.a n : ℤ) = (P4761790168591407212.a (n - 1) : ℤ) + (P4761790168591407212.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : 3 * (m / 3) ≤ m := by omega
    have h2 : m < 3 * (m / 3) + 3 := by omega
    constructor
    · have h1q : (3 : ℚ) * (((m / 3 : ℕ) : ℤ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
      linarith
    · have h2q : (m : ℚ) < 3 * (((m / 3 : ℕ) : ℤ) : ℚ) + 3 := by exact_mod_cast h2
      linarith
  have hBform : ∀ m : ℕ, P4342711291905320168.a m = 2 * (m : ℤ) + ((m / 3 : ℕ) : ℤ) + 1 := by
    intro m
    simp only [P4342711291905320168.a, SequenceMachineLib.memo_apply]
    have harg : ((4 * (m + 1) : ℤ) - 1 : ℚ) / 3 = ((4 * m + 3 : ℕ) : ℚ) / 3 := by
      push_cast
      ring
    rw [harg, hfloor (4 * m + 3), hdiv4 m]
    push_cast
    ring
  have hA0 : (P4761790168591407212.a 0 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  induction n with
  | zero =>
    rw [hA0, hBform 0]
    norm_num
  | succ n ih =>
    have hstep : (P4761790168591407212.a (n + 1) : ℤ) = (P4761790168591407212.a n : ℤ) + (P4761790168591407212.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    rw [hstep, ih, hBform (n + 1), hBform n, hFform (n + 1)]
    by_cases hmod : (n + 1) % 3 = 0
    · have hne : n + 1 ≠ 0 := by omega
      have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
      simp [hmod, hne, hdiv] <;> push_cast <;> ring
    · have hdiv : (n + 1) / 3 = n / 3 := by omega
      simp [hmod, hdiv] <;> push_cast <;> ring
