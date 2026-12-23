import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=2` -/
theorem A047399.P189288578906673728.correct : A047399.P189288578906673728.Spec := by
  have hf0 : P189288578906673728.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 2]) (step := fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P189288578906673728.f1] using h
  have hf1 : P189288578906673728.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 2]) (step := fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P189288578906673728.f1] using h
  have hf2 : P189288578906673728.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 2]) (step := fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P189288578906673728.f1] using h
  have hf3 : P189288578906673728.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 2]) (step := fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P189288578906673728.f1] using h
  have hf_step : ∀ n, 4 ≤ n → P189288578906673728.f1 n = P189288578906673728.f1 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 3, 3, 2]) (step := fun n f1 => f1 (n - 3)) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [P189288578906673728.f1, hlt] using h
  have hf_formula : ∀ n, P189288578906673728.f1 n = if n = 0 then 0 else if n % 3 = 0 then 2 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
      · have hn4 : 4 ≤ n := by omega
        have hih := ih (n - 3) (by omega)
        rw [hf_step n hn4, hih]
        have hmod : n % 3 = (n - 3) % 3 := by omega
        have hn0 : n ≠ 0 := by omega
        have hn30 : n - 3 ≠ 0 := by omega
        simp [hn0, hn30, ← hmod]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have hdecomp_nat : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
    have hdecomp : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      exact_mod_cast hdecomp_nat.symm
    have hmod_lt : ((m % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt m (by norm_num : 0 < 3)
    have hmod_nonneg : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) := by positivity
    have hcast : (((m / 3 : ℕ) : ℤ) : ℚ) = ((m / 3 : ℕ) : ℚ) := by norm_cast
    rw [hcast]
    have hdiv_eq : (m : ℚ) / 3 = ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) / 3 := by linarith [hdecomp]
    rw [hdiv_eq]
    constructor
    · linarith [hmod_nonneg]
    · linarith [hmod_lt]
  have hsucc : ∀ n, (P189288578906673728.a (n + 1) : ℤ) = (P189288578906673728.a n : ℤ) + (P189288578906673728.f1 (n + 1) : ℤ) := by
    intro n
    have hnat : P189288578906673728.a (n + 1) = P189288578906673728.a n + P189288578906673728.f1 (n + 1) := by
      simp only [P189288578906673728.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ]
    rw [hnat]
    push_cast
    ring
  have hmain : ∀ n, (P189288578906673728.a n : ℤ) = 3 * (n : ℤ) - ((n / 3 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [P189288578906673728.a, SequenceMachineLib.memo_apply, hf0]
    | succ n ih =>
      have hm0 : n + 1 ≠ 0 := by omega
      by_cases hmod : (n + 1) % 3 = 0
      · have hf : P189288578906673728.f1 (n + 1) = 2 := by
          rw [hf_formula]
          simp [hm0, hmod]
        have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        rw [hsucc n, ih, hf, hdiv]
        push_cast
        ring
      · have hf : P189288578906673728.f1 (n + 1) = 3 := by
          rw [hf_formula]
          simp [hm0, hmod]
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        rw [hsucc n, ih, hf, hdiv]
        push_cast
        ring
  intro n
  have htarget : A047399 (n + 1) = 3 * (n : ℤ) - ((n / 3 : ℕ) : ℤ) := by
    simp only [A047399, P14141221754204852956.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor]
  rw [hmain n, htarget]
