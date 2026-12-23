import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2, a(4)=2` -/
theorem A047392.P6213580964552096919.correct : A047392.P6213580964552096919.Spec := by
  have hf0 : P6213580964552096919.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 2, 2, 2]) (step := fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P6213580964552096919.f1] using h
  have hf1 : P6213580964552096919.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 2, 2, 2]) (step := fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P6213580964552096919.f1] using h
  have hf2 : P6213580964552096919.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 2, 2, 2]) (step := fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P6213580964552096919.f1] using h
  have hf3 : P6213580964552096919.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 2, 2, 2]) (step := fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P6213580964552096919.f1] using h
  have hf4 : P6213580964552096919.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 2, 2, 2]) (step := fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P6213580964552096919.f1] using h
  have hf_step : ∀ n, 5 ≤ n → P6213580964552096919.f1 n = P6213580964552096919.f1 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 1, 2, 2, 2]) (step := fun n f1 => f1 (n - 4)) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [P6213580964552096919.f1, hlt] using h
  have hf_form : ∀ k, 1 ≤ k → P6213580964552096919.f1 k = if k % 4 = 1 then 1 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hlt : k < 5
      · interval_cases k <;> simp [hf1, hf2, hf3, hf4]
      · have hih := ih (k - 4) (by omega) (by omega)
        have hmod : (k - 4) % 4 = k % 4 := by omega
        rw [hf_step k (by omega), hih, hmod]
  have hsum_nat : ∀ n, ∑ j ∈ Finset.range (n + 1), P6213580964552096919.f1 j = n + 3 * n / 4 := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
      show ∑ j ∈ Finset.range (n + 1 + 1), P6213580964552096919.f1 j = n + 1 + 3 * (n + 1) / 4
      rw [Finset.sum_range_succ, ih, hf_form (n + 1) (by omega)]
      have hdecomp : 4 * ((n + 1) / 4) + (n + 1) % 4 = n + 1 := Nat.div_add_mod (n + 1) 4
      set q := (n + 1) / 4 with hqdef
      have hr_cases : (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 1 ∨ (n + 1) % 4 = 2 ∨ (n + 1) % 4 = 3 := by
        have hlt : (n + 1) % 4 < 4 := by omega
        omega
      rcases hr_cases with hr | hr | hr | hr
      · have hd1 : 3 * (n + 1) / 4 = 3 * q := by omega
        have hd2 : 3 * n / 4 = 3 * q - 1 := by omega
        rw [hd1, hd2]
        split_ifs <;> omega
      · have hd1 : 3 * (n + 1) / 4 = 3 * q := by omega
        have hd2 : 3 * n / 4 = 3 * q := by omega
        rw [hd1, hd2]
        split_ifs <;> omega
      · have hd1 : 3 * (n + 1) / 4 = 3 * q + 1 := by omega
        have hd2 : 3 * n / 4 = 3 * q := by omega
        rw [hd1, hd2]
        split_ifs <;> omega
      · have hd1 : 3 * (n + 1) / 4 = 3 * q + 2 := by omega
        have hd2 : 3 * n / 4 = 3 * q + 1 := by omega
        rw [hd1, hd2]
        split_ifs <;> omega
  have hfloor : ∀ n : ℕ, ⌊3 * (n : ℚ) / 4⌋ = ((3 * n / 4 : ℕ) : ℤ) := by
    intro n
    have hle_nat : 4 * (3 * n / 4) ≤ 3 * n := by omega
    have hlt_nat : 3 * n < 4 * (3 * n / 4 + 1) := by omega
    rw [Int.floor_eq_iff]
    constructor
    · have hq : (4 : ℚ) * ((3 * n / 4 : ℕ) : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast hle_nat
      have hgoal : ((3 * n / 4 : ℕ) : ℚ) ≤ 3 * (n : ℚ) / 4 := by linarith
      exact_mod_cast hgoal
    · have hq : 3 * (n : ℚ) < (4 : ℚ) * (((3 * n / 4 : ℕ) : ℚ) + 1) := by exact_mod_cast hlt_nat
      have hgoal : 3 * (n : ℚ) / 4 < ((3 * n / 4 : ℕ) : ℚ) + 1 := by linarith
      exact_mod_cast hgoal
  intro n
  have h1 : (n + 1) - 1 = n := by omega
  have hA : A047392 (n + 1) = (n : ℤ) + ((3 * n / 4 : ℕ) : ℤ) := by
    simp [A047392, h1, A047392.P7919398381241261674.a, SequenceMachineLib.memo_apply, hfloor n]
  simp only [P6213580964552096919.a, SequenceMachineLib.memo_apply]
  rw [hsum_nat n, hA]
  push_cast <;> ring
