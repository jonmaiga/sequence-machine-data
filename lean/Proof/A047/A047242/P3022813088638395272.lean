import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047242.P3022813088638395272.correct : A047242.P3022813088638395272.Spec := by
  intro n
  show (P3022813088638395272.a n : ℤ) = P3888921886104642664.a n
  have hf0 : P3022813088638395272.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P3022813088638395272.f1] using h
  have hf1 : P3022813088638395272.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P3022813088638395272.f1] using h
  have hf2 : P3022813088638395272.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P3022813088638395272.f1] using h
  have hf3 : P3022813088638395272.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P3022813088638395272.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P3022813088638395272.f1 k = SequenceMachineLib.digitalRoot (P3022813088638395272.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P3022813088638395272.f1, hlt] using h
  have hFform : ∀ k, P3022813088638395272.f1 k = if k % 3 = 0 then (if k = 0 then 0 else 3) else k % 3 := by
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
          simp [h0, hk0, hk3ne, hkne] <;> norm_num [SequenceMachineLib.digitalRoot]
        · have hk0 : k % 3 ≠ 0 := by omega
          have hval : (k - 3) % 3 = 1 ∨ (k - 3) % 3 = 2 := by omega
          rcases hval with hval | hval
          · have hk1 : k % 3 = 1 := by omega
            simp [h0, hk0, hk1, hval] <;> norm_num [SequenceMachineLib.digitalRoot]
          · have hk2 : k % 3 = 2 := by omega
            simp [h0, hk0, hk2, hval] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P3022813088638395272.a n = ∑ j ∈ Finset.range (n + 1), P3022813088638395272.f1 j := by
    intro n
    simp [P3022813088638395272.a]
  have hAstep : ∀ n, 1 ≤ n → (P3022813088638395272.a n : ℤ) = (P3022813088638395272.a (n - 1) : ℤ) + (P3022813088638395272.f1 n : ℤ) := by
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
  have hBform : ∀ m : ℕ, P3888921886104642664.a m = (m : ℤ) + ((m / 3 : ℕ) : ℤ) + (((2 * m) / 3 : ℕ) : ℤ) := by
    intro m
    simp only [P3888921886104642664.a, SequenceMachineLib.memo_apply]
    rw [hfloor m]
    have harg : (((2 * (m + 1) : ℤ) - 2 : ℚ)) / 3 = (((2 * m : ℕ) : ℚ)) / 3 := by
      push_cast
      ring
    rw [harg, hfloor (2 * m)]
  have hA0 : (P3022813088638395272.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  induction n with
  | zero =>
    rw [hA0, hBform 0]
    norm_num
  | succ n ih =>
    have hstep : (P3022813088638395272.a (n + 1) : ℤ) = (P3022813088638395272.a n : ℤ) + (P3022813088638395272.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    rw [hstep, ih, hBform (n + 1), hBform n, hFform (n + 1)]
    by_cases hmod : (n + 1) % 3 = 0
    · have hne : n + 1 ≠ 0 := by omega
      have hdiv1 : (n + 1) / 3 = n / 3 + 1 := by omega
      have hdiv2 : (2 * (n + 1)) / 3 = (2 * n) / 3 + 1 := by omega
      simp [hmod, hne, hdiv1, hdiv2] <;> push_cast <;> ring
    · by_cases hmod1 : (n + 1) % 3 = 1
      · have hdiv1 : (n + 1) / 3 = n / 3 := by omega
        have hdiv2 : (2 * (n + 1)) / 3 = (2 * n) / 3 := by omega
        simp [hmod, hmod1, hdiv1, hdiv2] <;> push_cast <;> ring
      · have hmod2 : (n + 1) % 3 = 2 := by omega
        have hdiv1 : (n + 1) / 3 = n / 3 := by omega
        have hdiv2 : (2 * (n + 1)) / 3 = (2 * n) / 3 + 1 := by omega
        simp [hmod, hmod2, hdiv1, hdiv2] <;> push_cast <;> ring
