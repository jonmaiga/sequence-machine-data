import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=1` -/
theorem A047269.P12789486931494518075.correct : A047269.P12789486931494518075.Spec := by
  have hf : ∀ n : ℕ, A047269.P12789486931494518075.f1 n =
      if n = 0 then 0 else if n % 4 = 3 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [A047269.P12789486931494518075.f1, SequenceMachineLib.rec_of_lt]
      · have hn5 : 5 ≤ n := by omega
        have hlen : ([0, 1, 1, 3, 1] : List ℕ).length ≤ n := by simpa using hn5
        have hlt : n - 4 < n := by omega
        have hrec := SequenceMachineLib.rec_of_le ([0, 1, 1, 3, 1] : List ℕ)
          (fun n f1 => f1 (n - 4)) hlen
        have hL : A047269.P12789486931494518075.f1 n =
            A047269.P12789486931494518075.f1 (n - 4) := by
          simpa [A047269.P12789486931494518075.f1, hlt] using hrec
        rw [hL, ih (n - 4) hlt]
        have hne : n ≠ 0 := by omega
        have hne4 : n - 4 ≠ 0 := by omega
        have hmod : (n - 4) % 4 = n % 4 := by omega
        simp [hne, hne4, hmod]
  have hsumNatDiv : ∀ n : ℕ, (A047269.P12789486931494518075.a n : ℤ) =
      (n : ℤ) + 2 * (((n + 1) / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [A047269.P12789486931494518075.a, Finset.sum_range_succ, hf 0]
    | succ n ih =>
      have hsum : A047269.P12789486931494518075.a (n + 1) =
          A047269.P12789486931494518075.a n +
            A047269.P12789486931494518075.f1 (n + 1) := by
        simp only [A047269.P12789486931494518075.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsum]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [ih]
      by_cases hmod : (n + 1) % 4 = 3
      · have hne : n + 1 ≠ 0 := by omega
        have hfv : A047269.P12789486931494518075.f1 (n + 1) = 3 := by
          simp [hf (n + 1), hmod, hne]
        have hdiv : (n + 1 + 1) / 4 = (n + 1) / 4 + 1 := by omega
        rw [hfv, hdiv]
        push_cast
        ring
      · have hne : n + 1 ≠ 0 := by omega
        have hfv : A047269.P12789486931494518075.f1 (n + 1) = 1 := by
          simp [hf (n + 1), hmod, hne]
        have hdiv : (n + 1 + 1) / 4 = (n + 1) / 4 := by omega
        rw [hfv, hdiv]
        push_cast
        ring
  have hfloor : ∀ n : ℕ, ⌊((n : ℚ) + 1) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have h : ((n + 1) / 4) * 4 ≤ n + 1 := by omega
      exact_mod_cast h
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have h : n + 1 < (((n + 1) / 4 : ℕ) + 1) * 4 := by omega
      exact_mod_cast h
  intro n
  rw [hsumNatDiv n]
  have htarget : A047269 (n + 1) =
      (n : ℤ) + 2 * (((n + 1) / 4 : ℕ) : ℤ) := by
    simp only [A047269, A047269.P17480727104788875.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor n]
  rw [htarget]
