import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=2` -/
theorem A047282.P10771953347457427894.correct : A047282.P10771953347457427894.Spec := by
  have h0 : P10771953347457427894.f1 0 = 1 := by
    simp [P10771953347457427894.f1, SequenceMachineLib.rec_of_lt]
  have h1 : P10771953347457427894.f1 1 = 2 := by
    simp [P10771953347457427894.f1, SequenceMachineLib.rec_of_lt]
  have h2 : P10771953347457427894.f1 2 = 3 := by
    simp [P10771953347457427894.f1, SequenceMachineLib.rec_of_lt]
  have h3 : P10771953347457427894.f1 3 = 2 := by
    simp [P10771953347457427894.f1, SequenceMachineLib.rec_of_lt]
  have hf : ∀ m : ℕ, P10771953347457427894.f1 m =
      if m = 0 then 1 else if m % 3 = 2 then 3 else 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [h0, h1, h2, h3]
      · have hm4 : 4 ≤ m := by omega
        have hlt : m - 3 < m := by omega
        have hlen : [1, 2, 3, 2].length ≤ m := by
          simp
          omega
        have hrec : P10771953347457427894.f1 m =
            P10771953347457427894.f1 (m - 3) := by
          have h := SequenceMachineLib.rec_of_le (n := m)
            [1, 2, 3, 2] (fun n f => f (n - 3)) hlen
          simpa [P10771953347457427894.f1, hlt] using h
        rw [hrec, ih (m - 3) (by omega)]
        have hne1 : m ≠ 0 := by omega
        have hne2 : m - 3 ≠ 0 := by omega
        have hmod : (m - 3) % 3 = m % 3 := by omega
        simp [hne1, hne2, hmod]
  have ha : ∀ n : ℕ, P10771953347457427894.a n = 2 * n + 1 + (n + 1) / 3 := by
    intro n
    induction n with
    | zero => simp [P10771953347457427894.a, Finset.sum_range_succ, h0]
    | succ n ih =>
      have hsum : P10771953347457427894.a (n + 1) =
          P10771953347457427894.a n + P10771953347457427894.f1 (n + 1) := by
        simp [P10771953347457427894.a, Finset.sum_range_succ]
      have hf' : P10771953347457427894.f1 (n + 1) =
          if (n + 1) % 3 = 2 then 3 else 2 := by
        rw [hf (n + 1)]
        simp
      rw [hsum, ih, hf']
      by_cases hc : (n + 1) % 3 = 2
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        omega
  intro n
  rw [ha n]
  have hfloor : ⌊(n + 1 : ℚ) / 3⌋ = (((n + 1) / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hnat : n + 1 = 3 * ((n + 1) / 3) + (n + 1) % 3 := by omega
    have hdecomp : (n : ℚ) + 1 =
        3 * (((n + 1) / 3 : ℕ) : ℚ) + (((n + 1) % 3 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hrle : (((n + 1) % 3 : ℕ) : ℚ) ≤ 2 := by
      have hle : (n + 1) % 3 ≤ 2 := by omega
      exact_mod_cast hle
    have hrnn : (0 : ℚ) ≤ (((n + 1) % 3 : ℕ) : ℚ) := by positivity
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hRHS : A047282 (n + 1) =
      (2 * (n + 1) : ℤ) - 1 + ⌊(n + 1 : ℚ) / 3⌋ := rfl
  rw [hRHS, hfloor]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring
