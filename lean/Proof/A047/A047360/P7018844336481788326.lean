import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047360.P7018844336481788326.correct : A047360.P7018844336481788326.Spec := by
  have hF0 : A047360.P7018844336481788326.f1 0 = 1 := by
    simp [A047360.P7018844336481788326.f1, SequenceMachineLib.rec_of_lt]
  have hF1 : A047360.P7018844336481788326.f1 1 = 1 := by
    simp [A047360.P7018844336481788326.f1, SequenceMachineLib.rec_of_lt]
  have hF2 : A047360.P7018844336481788326.f1 2 = 1 := by
    simp [A047360.P7018844336481788326.f1, SequenceMachineLib.rec_of_lt]
  have hF3 : A047360.P7018844336481788326.f1 3 = 5 := by
    simp [A047360.P7018844336481788326.f1, SequenceMachineLib.rec_of_lt]
  have hFform : ∀ n : ℕ, A047360.P7018844336481788326.f1 n =
      (if n % 3 = 0 ∧ 0 < n then 5 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hF0]; decide
        · rw [hF1]; decide
        · rw [hF2]; decide
        · rw [hF3]; decide
      · have hn4 : 4 ≤ n := by omega
        have hlen : ([1, 1, 1, 5] : List ℕ).length ≤ n := by simpa using hn4
        have hlt : n - 3 < n := by omega
        have hrec := SequenceMachineLib.rec_of_le ([1, 1, 1, 5] : List ℕ)
          (fun n f1 => f1 (n - 3)) hlen
        have hL : A047360.P7018844336481788326.f1 n =
            A047360.P7018844336481788326.f1 (n - 3) := by
          simpa [A047360.P7018844336481788326.f1, hlt] using hrec
        have hmod : n % 3 = (n - 3) % 3 := by omega
        have hp1 : 0 < n := by omega
        have hp2 : 0 < n - 3 := by omega
        rw [hL, ih (n - 3) hlt, hmod]
        simp [hp1, hp2]
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = (((n / 3 : ℕ) : ℤ)) := by
    intro n
    rw [Int.floor_eq_iff]
    constructor
    · have hnat : 3 * (n / 3) ≤ n := by omega
      have hcast : 3 * (((n / 3 : ℕ) : ℤ) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast hnat
      linarith
    · have hnat : n < 3 * ((n / 3) + 1) := by omega
      have hcast : (n : ℚ) < 3 * ((((n / 3 : ℕ) : ℤ) : ℚ) + 1) := by
        exact_mod_cast hnat
      linarith
  have key : ∀ n : ℕ, ((A047360.P7018844336481788326.a n : ℕ) : ℤ) =
      4 * (((n / 3 : ℕ) : ℤ)) + ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero =>
      have ha0 : A047360.P7018844336481788326.a 0 = 1 := by
        simp [A047360.P7018844336481788326.a, hF0]
      rw [ha0]; norm_num
    | succ n ih =>
      have ha : A047360.P7018844336481788326.a (n + 1) =
          A047360.P7018844336481788326.a n +
            A047360.P7018844336481788326.f1 (n + 1) := by
        simp only [A047360.P7018844336481788326.a,
          SequenceMachineLib.memo_apply, Finset.sum_range_succ]
      have hcast : ((A047360.P7018844336481788326.a (n + 1) : ℕ) : ℤ) =
          ((A047360.P7018844336481788326.a n : ℕ) : ℤ) +
            ((A047360.P7018844336481788326.f1 (n + 1) : ℕ) : ℤ) := by
        rw [ha]; push_cast; ring
      rw [hcast, ih, hFform (n + 1)]
      by_cases hm : (n + 1) % 3 = 0
      · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        have hcond : ((n + 1) % 3 = 0 ∧ 0 < n + 1) := ⟨hm, by omega⟩
        rw [hdiv, if_pos hcond]
        push_cast
        ring
      · have hdiv : (n + 1) / 3 = n / 3 := by omega
        have hcond : ¬ ((n + 1) % 3 = 0 ∧ 0 < n + 1) := by
          intro hbad; exact hm hbad.1
        rw [hdiv, if_neg hcond]
        push_cast
        ring
  intro n
  have hn := key n
  rw [← hfloor n] at hn
  simpa [A047360, A047360.P1163644791764173806.a] using hn
