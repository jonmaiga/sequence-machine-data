import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047217.P13991157444841396765.correct : A047217.P13991157444841396765.Spec := by
  have hf0 : A047217.P13991157444841396765.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 1, 3]) (step := fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [A047217.P13991157444841396765.f1] using h
  have hf1 : A047217.P13991157444841396765.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 1, 3]) (step := fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [A047217.P13991157444841396765.f1] using h
  have hf2 : A047217.P13991157444841396765.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 1, 3]) (step := fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [A047217.P13991157444841396765.f1] using h
  have hf3 : A047217.P13991157444841396765.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 1, 3]) (step := fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [A047217.P13991157444841396765.f1] using h
  have hf_step : ∀ n, 4 ≤ n → A047217.P13991157444841396765.f1 n = A047217.P13991157444841396765.f1 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 1, 1, 3]) (step := fun n f1 => f1 (n - 3)) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [A047217.P13991157444841396765.f1, hlt] using h
  have hf_formula : ∀ n, A047217.P13991157444841396765.f1 n = if n = 0 then 0 else if n % 3 = 0 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
      · have hih := ih (n - 3) (by omega)
        have hmod : (n - 3) % 3 = n % 3 := by omega
        rw [hf_step n (by omega), hih]
        simp [show n - 3 ≠ 0 by omega, show n ≠ 0 by omega, hmod]
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have hle : 3 * (n / 3) ≤ n := by omega
    have hmodlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hlt : n < 3 * (n / 3 + 1) := by omega
    have hleQ : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle
    have hltQ : (n : ℚ) < 3 * (((n / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast hlt
    constructor <;> linarith
  have key : ∀ n, (A047217.P13991157444841396765.a n : ℤ) = (n : ℤ) + 2 * ⌊(n : ℚ) / 3⌋ := by
    intro n
    induction n with
    | zero =>
      simp [A047217.P13991157444841396765.a, hf0]
    | succ n ih =>
      have ha_succ : A047217.P13991157444841396765.a (n + 1) =
          A047217.P13991157444841396765.a n + A047217.P13991157444841396765.f1 (n + 1) := by
        simp only [A047217.P13991157444841396765.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      have hcast : (A047217.P13991157444841396765.a (n + 1) : ℤ) =
          (A047217.P13991157444841396765.a n : ℤ) + (A047217.P13991157444841396765.f1 (n + 1) : ℤ) := by
        exact_mod_cast ha_succ
      have hf_eq : (A047217.P13991157444841396765.f1 (n + 1) : ℤ) =
          if (n + 1) % 3 = 0 then (3 : ℤ) else 1 := by
        rw [hf_formula (n + 1)]
        simp [show n + 1 ≠ 0 by omega]
      have key_succ : (A047217.P13991157444841396765.a (n + 1) : ℤ) =
          ((n + 1 : ℕ) : ℤ) + 2 * ⌊((n + 1 : ℕ) : ℚ) / 3⌋ := by
        rw [hcast, ih, hf_eq]
        simp only [hfloor]
        by_cases hm : (n + 1) % 3 = 0
        · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
          rw [if_pos hm, hdiv]
          push_cast
          omega
        · have hdiv : (n + 1) / 3 = n / 3 := by omega
          rw [if_neg hm, hdiv]
          push_cast
          omega
      exact key_succ
  intro n
  have h1 : n + 1 - 1 = n := by omega
  simp only [A047217, h1, A047217.P5680528817059073200.a, SequenceMachineLib.memo_apply]
  exact key n
