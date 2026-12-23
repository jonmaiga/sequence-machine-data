import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[7-a(n-1)]` with `a(0)=2, a(1)=3` -/
theorem A047385.P15417840931181310561.correct : A047385.P15417840931181310561.Spec := by
  have hf0 : P15417840931181310561.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3] (fun n f1 => 7 - f1 (n - 1)) (n := 0) (by decide)
    simp at h
    exact h
  have hf1 : P15417840931181310561.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3] (fun n f1 => 7 - f1 (n - 1)) (n := 1) (by decide)
    simp at h
    exact h
  have hf_rec : ∀ n, 2 ≤ n → P15417840931181310561.f1 n = 7 - P15417840931181310561.f1 (n - 1) := by
    intro n hn
    have hlen : [(2 : ℤ), 3].length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3] (fun n f1 => 7 - f1 (n - 1)) (n := n) hlen
    have hlt : n - 1 < n := by omega
    simp [hlt] at h
    exact h
  have hf_formula : ∀ n, P15417840931181310561.f1 n = if n = 0 then 2 else if n % 2 = 1 then 3 else 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [hf0]
      · by_cases hn1 : n = 1
        · subst hn1
          simp [hf1]
        · have hn2 : 2 ≤ n := by omega
          have hlt : n - 1 < n := by omega
          have hnm1 : n - 1 ≠ 0 := by omega
          rw [hf_rec n hn2, ih (n - 1) hlt]
          by_cases hpar : n % 2 = 1
          · have hpar' : (n - 1) % 2 ≠ 1 := by omega
            simp [hn0, hnm1, hpar, hpar']
          · have hpar' : (n - 1) % 2 = 1 := by omega
            simp [hn0, hnm1, hpar, hpar']
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 2⌋ = (((m / 2 : ℕ) : ℤ)) := by
    intro m
    rw [Int.floor_eq_iff]
    have hm : m = 2 * (m / 2) + m % 2 := by omega
    have hmQ : (m : ℚ) = 2 * (((m / 2 : ℕ) : ℚ)) + (((m % 2 : ℕ) : ℚ)) := by
      exact_mod_cast hm
    have hmod : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hr0 : (0 : ℚ) ≤ (((m % 2 : ℕ) : ℚ)) := by positivity
    have hr2 : (((m % 2 : ℕ) : ℚ)) < 2 := by exact_mod_cast hmod
    have hcast : ((((m / 2 : ℕ) : ℤ) : ℚ)) = (((m / 2 : ℕ) : ℚ)) := by norm_cast
    rw [hcast]
    constructor <;> linarith
  have hsum : ∀ n, (∑ j ∈ Finset.range (n + 1), P15417840931181310561.f1 j) = 4 * ((n : ℤ) + 1) - 2 - (((n + 1) / 2 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [hf0]
    | succ n ih =>
      have hn1 : n + 1 ≠ 0 := by omega
      by_cases hpar : (n + 1) % 2 = 1
      · have hF : P15417840931181310561.f1 (n + 1) = 3 := by
          have h := hf_formula (n + 1)
          simp [hn1, hpar] at h
          exact h
        have hd : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
        rw [Finset.sum_range_succ, ih, hF, hd]
        push_cast
        ring
      · have hF : P15417840931181310561.f1 (n + 1) = 4 := by
          have h := hf_formula (n + 1)
          simp [hn1, hpar] at h
          exact h
        have hd : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
        rw [Finset.sum_range_succ, ih, hF, hd]
        push_cast
        ring
  intro n
  show (∑ j ∈ Finset.range (n + 1), P15417840931181310561.f1 j) = A047385 (n + 1)
  rw [hsum n]
  simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [show ((n : ℚ) + 1) = (((n + 1 : ℕ)) : ℚ) by simp, hfloor (n + 1)]
