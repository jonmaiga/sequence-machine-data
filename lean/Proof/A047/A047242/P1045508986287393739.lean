import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047242.P1045508986287393739.correct : A047242.P1045508986287393739.Spec := by
  have h0 : P1045508986287393739.f1 0 = 0 := by
    simp [P1045508986287393739.f1, SequenceMachineLib.rec_of_lt]
  have h1 : P1045508986287393739.f1 1 = 1 := by
    simp [P1045508986287393739.f1, SequenceMachineLib.rec_of_lt]
  have h2 : P1045508986287393739.f1 2 = 2 := by
    simp [P1045508986287393739.f1, SequenceMachineLib.rec_of_lt]
  have h3 : P1045508986287393739.f1 3 = 3 := by
    simp [P1045508986287393739.f1, SequenceMachineLib.rec_of_lt]
  have hf : ∀ m : ℕ, P1045508986287393739.f1 m =
      if m % 3 = 0 ∧ m ≠ 0 then 3 else m % 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [h0, h1, h2, h3]
      · have hm4 : 4 ≤ m := by omega
        have hlt : m - 3 < m := by omega
        have hlen : [0, 1, 2, 3].length ≤ m := by
          simp
          omega
        have hrec : P1045508986287393739.f1 m =
            P1045508986287393739.f1 (m - 3) := by
          have h := SequenceMachineLib.rec_of_le (n := m)
            [0, 1, 2, 3] (fun n f => f (n - 3)) hlen
          simpa [P1045508986287393739.f1, hlt] using h
        have hiff : ((m - 3) % 3 = 0 ∧ m - 3 ≠ 0) ↔
            (m % 3 = 0 ∧ m ≠ 0) := by
          constructor <;> intro h <;> obtain ⟨ha, hb⟩ := h <;>
            constructor <;> omega
        rw [hrec, ih (m - 3) (by omega)]
        by_cases hcond : (m - 3) % 3 = 0 ∧ m - 3 ≠ 0
        · have hcond2 : m % 3 = 0 ∧ m ≠ 0 := hiff.mp hcond
          simp [hcond, hcond2]
        · have hcond2 : ¬ (m % 3 = 0 ∧ m ≠ 0) :=
            fun hh => hcond (hiff.mpr hh)
          rw [if_neg hcond, if_neg hcond2]
          omega
  have ha : ∀ n : ℕ, P1045508986287393739.a n = n + n / 3 + (2 * n) / 3 := by
    intro n
    induction n with
    | zero => simp [P1045508986287393739.a, Finset.sum_range_succ, h0]
    | succ n ih =>
      have hsum : P1045508986287393739.a (n + 1) =
          P1045508986287393739.a n + P1045508986287393739.f1 (n + 1) := by
        simp [P1045508986287393739.a, Finset.sum_range_succ]
      rw [hsum, ih, hf (n + 1)]
      by_cases hc0 : (n + 1) % 3 = 0
      · have hcond : (n + 1) % 3 = 0 ∧ n + 1 ≠ 0 := ⟨hc0, by omega⟩
        rw [if_pos hcond]
        have hdiv1 : (n + 1) / 3 = n / 3 + 1 := by omega
        have hdiv2 : (2 * (n + 1)) / 3 = (2 * n) / 3 + 1 := by omega
        rw [hdiv1, hdiv2]
        ring
      · have hcond : ¬ ((n + 1) % 3 = 0 ∧ n + 1 ≠ 0) := by
          intro h
          exact hc0 h.1
        rw [if_neg hcond]
        have hr : (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
        rcases hr with hr | hr
        · have hdiv1 : (n + 1) / 3 = n / 3 := by omega
          have hdiv2 : (2 * (n + 1)) / 3 = (2 * n) / 3 := by omega
          rw [hr, hdiv1, hdiv2]
          ring
        · have hdiv1 : (n + 1) / 3 = n / 3 := by omega
          have hdiv2 : (2 * (n + 1)) / 3 = (2 * n) / 3 + 1 := by omega
          rw [hr, hdiv1, hdiv2]
          ring
  intro n
  rw [ha n]
  have hfloor1 : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hnat : n = 3 * (n / 3) + n % 3 := by omega
    have hdecomp : (n : ℚ) =
        3 * (((n / 3 : ℕ) : ℚ)) + (((n % 3 : ℕ) : ℚ)) := by
      exact_mod_cast hnat
    have hr3nat : n % 3 ≤ 2 := by omega
    have hr3 : (((n % 3 : ℕ) : ℚ)) ≤ 2 := by exact_mod_cast hr3nat
    have hmodnn : (0 : ℚ) ≤ (((n % 3 : ℕ) : ℚ)) := by positivity
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hfloor2 : ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ =
      (((2 * n) / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hnat : 2 * n = 3 * ((2 * n) / 3) + (2 * n) % 3 := by omega
    have hdecomp : (2 * (n : ℚ)) =
        3 * ((((2 * n) / 3 : ℕ) : ℚ)) + ((((2 * n) % 3 : ℕ) : ℚ)) := by
      exact_mod_cast hnat
    have hr3nat : (2 * n) % 3 ≤ 2 := by omega
    have hr3 : ((((2 * n) % 3 : ℕ) : ℚ)) ≤ 2 := by exact_mod_cast hr3nat
    have hmodnn : (0 : ℚ) ≤ ((((2 * n) % 3 : ℕ) : ℚ)) := by positivity
    have hrhs : ((2 * (n + 1) : ℤ) - 2 : ℚ) = 2 * (n : ℚ) := by
      push_cast
      ring
    rw [hrhs]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hRHS : A047242 (n + 1) =
      (n : ℤ) + ⌊(n : ℚ) / 3⌋ + ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ := rfl
  rw [hRHS, hfloor1, hfloor2]
  simp only [Nat.cast_add]
