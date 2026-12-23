import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=1` -/
theorem A047281.P16315182807104679855.correct : A047281.P16315182807104679855.Spec := by
  have hF0 : A047281.P16315182807104679855.f1 0 = 0 := by
    simp [A047281.P16315182807104679855.f1, SequenceMachineLib.rec_of_lt]
  have hF1 : A047281.P16315182807104679855.f1 1 = 3 := by
    simp [A047281.P16315182807104679855.f1, SequenceMachineLib.rec_of_lt]
  have hF2 : A047281.P16315182807104679855.f1 2 = 3 := by
    simp [A047281.P16315182807104679855.f1, SequenceMachineLib.rec_of_lt]
  have hF3 : A047281.P16315182807104679855.f1 3 = 1 := by
    simp [A047281.P16315182807104679855.f1, SequenceMachineLib.rec_of_lt]
  have hfloor : ∀ q r : ℕ, r < 3 → ⌊((3 * q + r : ℕ) : ℚ) / 3⌋ = (q : ℤ) := by
    intro q r hr
    rw [Int.floor_eq_iff]
    push_cast
    have hrq : (r : ℚ) < 3 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    refine ⟨?_, ?_⟩ <;> linarith
  have hG : ∀ n : ℕ, A047281.P516580499956932432.a n =
      3 * (n : ℤ) - 2 * (((n / 3 : ℕ)) : ℤ) := by
    intro n
    have hf : ⌊(n : ℚ) / 3⌋ = (((n / 3 : ℕ)) : ℤ) := by
      have h := hfloor (n / 3) (n % 3) (Nat.mod_lt n (by norm_num))
      have heq : 3 * (n / 3) + n % 3 = n := by omega
      rw [heq] at h
      exact h
    simp only [A047281.P516580499956932432.a, SequenceMachineLib.memo_apply]
    rw [hf]
  have hF : ∀ n : ℕ, A047281.P16315182807104679855.f1 n =
      if n = 0 then 0 else if n % 3 = 0 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · have hn4 : 4 ≤ n := by omega
        have hlen : ([0, 3, 3, 1] : List ℕ).length ≤ n := by simpa using hn4
        have hlt : n - 3 < n := by omega
        have hrec := SequenceMachineLib.rec_of_le ([0, 3, 3, 1] : List ℕ)
          (fun n f1 => f1 (n - 3)) hlen
        have hL : A047281.P16315182807104679855.f1 n =
            A047281.P16315182807104679855.f1 (n - 3) := by
          simpa [A047281.P16315182807104679855.f1, hlt] using hrec
        have hne : n ≠ 0 := by omega
        have hne3 : n - 3 ≠ 0 := by omega
        have hmod : n % 3 = (n - 3) % 3 := by omega
        rw [hL, ih (n - 3) hlt, if_neg hne3, if_neg hne, hmod]
  have key : ∀ n : ℕ, (A047281.P16315182807104679855.a n : ℤ) =
      A047281.P516580499956932432.a n := by
    intro n
    induction n with
    | zero =>
      simp [A047281.P16315182807104679855.a, SequenceMachineLib.memo_apply, hF0, hG 0]
    | succ n ih =>
      have ha : A047281.P16315182807104679855.a (n + 1) =
          A047281.P16315182807104679855.a n +
            A047281.P16315182807104679855.f1 (n + 1) := by
        simp only [A047281.P16315182807104679855.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      have haZ : (A047281.P16315182807104679855.a (n + 1) : ℤ) =
          (A047281.P16315182807104679855.a n : ℤ) +
            (A047281.P16315182807104679855.f1 (n + 1) : ℤ) := by
        exact_mod_cast ha
      rw [haZ, ih, hG (n + 1), hG n]
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hcases with hc | hc | hc
      · have hfval : A047281.P16315182807104679855.f1 (n + 1) = 3 := by
          have hne1 : n + 1 ≠ 0 := by omega
          have hmodne : ¬ (n + 1) % 3 = 0 := by omega
          rw [hF (n + 1), if_neg hne1, if_neg hmodne]
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        rw [hfval, hdiv]
        push_cast
        ring
      · have hfval : A047281.P16315182807104679855.f1 (n + 1) = 3 := by
          have hne1 : n + 1 ≠ 0 := by omega
          have hmodne : ¬ (n + 1) % 3 = 0 := by omega
          rw [hF (n + 1), if_neg hne1, if_neg hmodne]
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        rw [hfval, hdiv]
        push_cast
        ring
      · have hfval : A047281.P16315182807104679855.f1 (n + 1) = 1 := by
          have hne1 : n + 1 ≠ 0 := by omega
          have hmodeq : (n + 1) % 3 = 0 := by omega
          rw [hF (n + 1), if_neg hne1, if_pos hmodeq]
        have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        rw [hfval, hdiv]
        push_cast
        ring
  intro n
  simpa [A047281] using key n
