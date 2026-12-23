import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047217.P14810445841281101556.correct : A047217.P14810445841281101556.Spec := by
  have hf0 : P14810445841281101556.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3] (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P14810445841281101556.f1] using h
  have hf1 : P14810445841281101556.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3] (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P14810445841281101556.f1] using h
  have hf2 : P14810445841281101556.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3] (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P14810445841281101556.f1] using h
  have hf3 : P14810445841281101556.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3] (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P14810445841281101556.f1] using h
  have hfstep : ∀ m, 4 ≤ m → P14810445841281101556.f1 m = P14810445841281101556.f1 (m - 3) := by
    intro m hm
    have hlen : ([0, 1, 1, 3] : List ℕ).length ≤ m := by
      show 4 ≤ m
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 3] (fun n f1 => f1 (n - 3)) (n := m) hlen
    simpa [P14810445841281101556.f1, show m - 3 < m by omega] using h
  have hf : ∀ n, P14810445841281101556.f1 n = if n = 0 then 0 else if n % 3 = 0 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
      · have hn4ge : 4 ≤ n := by omega
        rw [hfstep n hn4ge, IH (n - 3) (by omega)]
        have hne : n - 3 ≠ 0 := by omega
        have hn0 : n ≠ 0 := by omega
        have hmod : (n - 3) % 3 = n % 3 := by omega
        simp [hne, hn0, hmod]
  have hS : ∀ n, ∑ j ∈ Finset.range (n + 1), P14810445841281101556.f1 j = n + 2 * (n / 3) := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ k IH =>
      have hkmod := Nat.mod_add_div k 3
      have hk1mod := Nat.mod_add_div (k + 1) 3
      have hkm : k % 3 < 3 := Nat.mod_lt k (by decide)
      have hk1m : (k + 1) % 3 < 3 := Nat.mod_lt (k + 1) (by decide)
      rw [Finset.sum_range_succ, IH, hf (k + 1)]
      have h1 : k + 1 ≠ 0 := by omega
      by_cases h2 : (k + 1) % 3 = 0
      · rw [if_neg h1, if_pos h2]
        omega
      · rw [if_neg h1, if_neg h2]
        omega
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    have h1 : n / 3 * 3 ≤ n := Nat.div_mul_le_self n 3
    have h2 : n < (n / 3 + 1) * 3 := by omega
    rw [Int.floor_eq_iff]
    constructor
    · have hle : (((n / 3 * 3 : ℕ)) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      push_cast at hle
      have hgoal : ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) / 3 := by linarith
      exact_mod_cast hgoal
    · have hlt : (n : ℚ) < (((n / 3 + 1) * 3 : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at hlt
      have hgoal : (n : ℚ) / 3 < ((n / 3 : ℕ) : ℚ) + 1 := by linarith
      exact_mod_cast hgoal
  intro n
  simp only [P14810445841281101556.a, A047217, P5680528817059073200.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hS n, hfloor n]
  push_cast
  ring
