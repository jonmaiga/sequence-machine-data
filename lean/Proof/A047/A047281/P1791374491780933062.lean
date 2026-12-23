import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%4]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=1` -/
theorem A047281.P1791374491780933062.correct : A047281.P1791374491780933062.Spec := by
  intro n
  have hf0 : P1791374491780933062.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % 4) (n := 0) (by decide)
    simpa [P1791374491780933062.f1] using h
  have hf1 : P1791374491780933062.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % 4) (n := 1) (by decide)
    simpa [P1791374491780933062.f1] using h
  have hf2 : P1791374491780933062.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % 4) (n := 2) (by decide)
    simpa [P1791374491780933062.f1] using h
  have hf3 : P1791374491780933062.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % 4) (n := 3) (by decide)
    simpa [P1791374491780933062.f1] using h
  have hf : ∀ n : ℕ, P1791374491780933062.f1 n =
      if n = 0 then 0 else if n % 3 = 1 then 3 else if n % 3 = 2 then 3 else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
    · have hn4 : 4 ≤ n := by omega
      have hlt : n - 3 < n := by omega
      have hfn : P1791374491780933062.f1 n = P1791374491780933062.f1 (n - 3) % 4 := by
        have h := SequenceMachineLib.rec_of_le ([0, 3, 3, 1] : List ℕ)
          (fun n f1 => f1 (n - 3) % 4) (n := n) (by simp; omega)
        simpa [P1791374491780933062.f1, hlt] using h
      rw [hfn, ih (n - 3) hlt]
      have hmod : (n - 3) % 3 = n % 3 := by omega
      have hn0 : n ≠ 0 := by omega
      have hnm0 : n - 3 ≠ 0 := by omega
      rw [if_neg hnm0, if_neg hn0, hmod]
      split_ifs <;> simp_all
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = ((k / 3 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have hcast : (((k / 3 : ℕ) : ℤ) : ℚ) = ((k / 3 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [hcast]
    constructor
    · have h1 : 3 * (k / 3) ≤ k := by omega
      have h1q : (3 : ℚ) * ((k / 3 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
      linarith
    · have h2 : k < 3 * (k / 3 + 1) := by omega
      have h2q : (k : ℚ) < 3 * (((k / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
      linarith
  have hsum : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1), P1791374491780933062.f1 j : ℕ) : ℤ) =
      3 * (n : ℤ) - 2 * (((n / 3 : ℕ)) : ℤ) := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ k ih =>
      have hk0 : k + 1 ≠ 0 := by omega
      have hmod_or : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
      rcases hmod_or with hm | hm | hm
      · have hfval : P1791374491780933062.f1 (k + 1) = 1 := by
          rw [hf (k + 1)]
          simp [hk0, hm]
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [Finset.sum_range_succ, Nat.cast_add, ih, hfval, hdiv]
        push_cast
        ring
      · have hfval : P1791374491780933062.f1 (k + 1) = 3 := by
          rw [hf (k + 1)]
          simp [hk0, hm]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [Finset.sum_range_succ, Nat.cast_add, ih, hfval, hdiv]
        push_cast
        ring
      · have hfval : P1791374491780933062.f1 (k + 1) = 3 := by
          rw [hf (k + 1)]
          simp [hk0, hm]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [Finset.sum_range_succ, Nat.cast_add, ih, hfval, hdiv]
        push_cast
        ring
  have hnn : n + 1 - 1 = n := by omega
  have hRHS : A047281 (n + 1) = 3 * (n : ℤ) - 2 * (((n / 3 : ℕ)) : ℤ) := by
    simp only [A047281, A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, hnn]
    rw [hfloor n]
  simp only [P1791374491780933062.a, SequenceMachineLib.memo_apply]
  rw [hRHS]
  exact hsum n
