import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047349.P1430616358230974423.correct : A047349.P1430616358230974423.Spec := by
  have hf0 : P1430616358230974423.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P1430616358230974423.f1] using h
  have hf1 : P1430616358230974423.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P1430616358230974423.f1] using h
  have hf2 : P1430616358230974423.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P1430616358230974423.f1] using h
  have hf3 : P1430616358230974423.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P1430616358230974423.f1] using h
  have hf_step : ∀ n, 4 ≤ n → P1430616358230974423.f1 n = P1430616358230974423.f1 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 2, 2, 3]) (step := fun n f1 => f1 (n - 3)) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [P1430616358230974423.f1, hlt] using h
  have hf_formula : ∀ n, P1430616358230974423.f1 n = if n = 0 then 0 else if n % 3 = 0 then 3 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3]
      · have hn4 : 4 ≤ n := by omega
        have hmod : (n - 3) % 3 = n % 3 := by omega
        rw [hf_step n hn4, ih (n - 3) (by omega)]
        simp [show n - 3 ≠ 0 by omega, show n ≠ 0 by omega, hmod]
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), P1430616358230974423.f1 j = n / 3 + 2 * n := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
      have hne : n + 1 ≠ 0 := by omega
      rw [Finset.sum_range_succ, ih, hf_formula (n + 1)]
      by_cases hmod : (n + 1) % 3 = 0
      · have hval : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 3 = 0 then (3 : ℕ) else (2 : ℕ)) = 3 := by simp [hne, hmod]
        rw [hval]
        omega
      · have hval : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 3 = 0 then (3 : ℕ) else (2 : ℕ)) = 2 := by simp [hne, hmod]
        rw [hval]
        omega
  intro n
  have ha_eq : P1430616358230974423.a n = n / 3 + 2 * n := by
    simp only [P1430616358230974423.a, SequenceMachineLib.memo_apply]
    exact hsum n
  have h1 : n + 1 - 1 = n := by omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hdecompNat : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    have hdecomp : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      have h' : ((3 * (n / 3) + n % 3 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hdecompNat
      push_cast at h'
      linarith
    have hcast : (((n / 3 : ℕ) : ℤ) : ℚ) = ((n / 3 : ℕ) : ℚ) := by simp only [Int.cast_natCast]
    rw [hcast]
    have hnn : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
    have hlt : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmod_lt
    constructor <;> linarith
  simp only [A047349, h1, A047349.P15323562708383283295.a, SequenceMachineLib.memo_apply, hfloor, ha_eq]
  push_cast
  ring
