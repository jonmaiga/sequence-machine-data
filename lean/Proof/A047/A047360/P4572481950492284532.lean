import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047360.P4572481950492284532.correct : A047360.P4572481950492284532.Spec := by
  intro n
  have hf : ∀ k : ℕ, P4572481950492284532.f1 k =
      if k % 3 = 0 ∧ k ≠ 0 then 5 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · have hlen : (0 : ℕ) < ([1, 1, 1, 5] : List ℕ).length := by decide
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5]
            (fun n f1 => f1 (n - 3)) (n := 0) hlen
          simpa [P4572481950492284532.f1] using h
        · have hlen : (1 : ℕ) < ([1, 1, 1, 5] : List ℕ).length := by decide
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5]
            (fun n f1 => f1 (n - 3)) (n := 1) hlen
          simpa [P4572481950492284532.f1] using h
        · have hlen : (2 : ℕ) < ([1, 1, 1, 5] : List ℕ).length := by decide
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5]
            (fun n f1 => f1 (n - 3)) (n := 2) hlen
          simpa [P4572481950492284532.f1] using h
        · have hlen : (3 : ℕ) < ([1, 1, 1, 5] : List ℕ).length := by decide
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 5]
            (fun n f1 => f1 (n - 3)) (n := 3) hlen
          simpa [P4572481950492284532.f1] using h
      · have hlen : ([1, 1, 1, 5] : List ℕ).length ≤ k := by
          show 4 ≤ k
          omega
        have h2 : P4572481950492284532.f1 k = P4572481950492284532.f1 (k - 3) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 5]
            (fun n f1 => f1 (n - 3)) (n := k) hlen
          have hlt : k - 3 < k := by omega
          dsimp only at h
          rw [if_pos hlt] at h
          exact h
        rw [h2, ih (k - 3) (by omega)]
        by_cases hc : k % 3 = 0
        · have hc3 : (k - 3) % 3 = 0 := by omega
          have hne3 : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          rw [if_pos ⟨hc3, hne3⟩, if_pos ⟨hc, hkne⟩]
        · have hc3 : ¬ (k - 3) % 3 = 0 := by omega
          rw [if_neg (fun h => hc3 h.1), if_neg (fun h => hc h.1)]
  have hs : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P4572481950492284532.f1 j =
      4 * (n / 3) + (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      by_cases hc : (k + 1) % 3 = 0
      · have hne : k + 1 ≠ 0 := by omega
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [if_pos ⟨hc, hne⟩, hdiv]
        omega
      · have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [if_neg (fun h => hc h.1), hdiv]
        omega
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · have h1 : (m / 3) * 3 ≤ m := by omega
      have hq : ((m / 3 : ℕ) : ℚ) * 3 ≤ (m : ℚ) := by exact_mod_cast h1
      rw [Int.cast_natCast, le_div_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      exact hq
    · have h1 : m < ((m / 3) + 1) * 3 := by omega
      have hq : (m : ℚ) < (((m / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast h1
      rw [Int.cast_natCast, div_lt_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      exact hq
  simp only [P4572481950492284532.a, SequenceMachineLib.memo_apply,
    A047360, A047360.P1163644791764173806.a, Nat.add_sub_cancel]
  rw [hs n, hfloor n]
  push_cast
  ring
