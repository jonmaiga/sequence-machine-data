import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=2` -/
theorem A047390.P12461202975203022189.correct : A047390.P12461202975203022189.Spec := by
  intro n
  show (P12461202975203022189.a n : ℤ) = P16633236360033250436.a n
  have hf0 : P12461202975203022189.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P12461202975203022189.f1] using h
  have hf1 : P12461202975203022189.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P12461202975203022189.f1] using h
  have hf2 : P12461202975203022189.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P12461202975203022189.f1] using h
  have hf3 : P12461202975203022189.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P12461202975203022189.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P12461202975203022189.f1 k = SequenceMachineLib.digitalRoot (P12461202975203022189.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 3, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P12461202975203022189.f1, hlt] using h
  have hFform : ∀ k, P12461202975203022189.f1 k = if k = 0 then 0 else if k % 3 = 1 then 3 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h0 : (k - 3) % 3 = 1
        · have hk0 : k % 3 = 1 := by omega
          have hk3ne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk0 : k % 3 ≠ 1 := by omega
          have hk3ne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne]
          norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P12461202975203022189.a n = ∑ j ∈ Finset.range (n + 1), P12461202975203022189.f1 j := by
    intro n
    simp [P12461202975203022189.a]
  have hAstep : ∀ n, 1 ≤ n → (P12461202975203022189.a n : ℤ) = (P12461202975203022189.a (n - 1) : ℤ) + (P12461202975203022189.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hceil : ∀ m : ℕ, ⌈(m : ℚ) / 3⌉ = (((m + 2) / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.ceil_eq_iff]
    have h1 : 3 * ((m + 2) / 3) ≤ m + 2 := by omega
    have hup : m ≤ 3 * ((m + 2) / 3) := by omega
    constructor
    · have h1q : (3 : ℚ) * ((((m + 2) / 3 : ℕ) : ℤ) : ℚ) ≤ (m : ℚ) + 2 := by exact_mod_cast h1
      linarith
    · have hupq : (m : ℚ) ≤ 3 * ((((m + 2) / 3 : ℕ) : ℤ) : ℚ) := by exact_mod_cast hup
      linarith
  have hBform : ∀ m : ℕ, P16633236360033250436.a m = 2 * (m : ℤ) + (((m + 2) / 3 : ℕ) : ℤ) := by
    intro m
    simp only [P16633236360033250436.a, SequenceMachineLib.memo_apply]
    rw [hceil m]
  have hA0 : (P12461202975203022189.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  induction n with
  | zero =>
    rw [hA0, hBform 0]
    norm_num
  | succ n ih =>
    have hstep : (P12461202975203022189.a (n + 1) : ℤ) = (P12461202975203022189.a n : ℤ) + (P12461202975203022189.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    rw [hstep, ih, hBform (n + 1), hBform n, hFform (n + 1)]
    by_cases hmod : (n + 1) % 3 = 1
    · have hne : n + 1 ≠ 0 := by omega
      have hdiv : (n + 1 + 2) / 3 = (n + 2) / 3 + 1 := by omega
      simp [hmod, hne, hdiv] <;> push_cast <;> ring
    · have hne : n + 1 ≠ 0 := by omega
      have hdiv : (n + 1 + 2) / 3 = (n + 2) / 3 := by omega
      simp [hmod, hne, hdiv] <;> push_cast <;> ring
