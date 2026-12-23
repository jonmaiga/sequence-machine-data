import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, a(n-3))]` with `a(0)=2, a(1)=2, a(2)=1, a(3)=3` -/
theorem A047261.P2656662562628600616.correct : A047261.P2656662562628600616.Spec := by
  show ∀ n, (P2656662562628600616.a n : ℤ) = A047261 (n + 1)
  have hf0 : P2656662562628600616.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 2, 1, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (0 : ℕ) < ([2, 2, 1, 3] : List ℕ).length by decide)
    simpa [P2656662562628600616.f1] using h
  have hf1 : P2656662562628600616.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 2, 1, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (1 : ℕ) < ([2, 2, 1, 3] : List ℕ).length by decide)
    simpa [P2656662562628600616.f1] using h
  have hf2 : P2656662562628600616.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 2, 1, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (2 : ℕ) < ([2, 2, 1, 3] : List ℕ).length by decide)
    simpa [P2656662562628600616.f1] using h
  have hf3 : P2656662562628600616.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 2, 1, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (3 : ℕ) < ([2, 2, 1, 3] : List ℕ).length by decide)
    simpa [P2656662562628600616.f1] using h
  have hf : ∀ k, P2656662562628600616.f1 k = if k % 3 = 0 then (if k = 0 then 2 else 3) else if k % 3 = 1 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hfk : P2656662562628600616.f1 k = Nat.land 3 (P2656662562628600616.f1 (k - 3)) := by
          have hlen : ([2, 2, 1, 3] : List ℕ).length = 4 := rfl
          have hstep := SequenceMachineLib.rec_of_le ([2, 2, 1, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show ([2, 2, 1, 3] : List ℕ).length ≤ k by omega)
          have hlt : k - 3 < k := by omega
          simpa [P2656662562628600616.f1, hlt] using hstep
        have ihk := ih (k - 3) (by omega)
        rw [hfk, ihk]
        have hmod : (k - 3) % 3 = k % 3 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        by_cases h0 : k % 3 = 0 <;> by_cases h1 : k % 3 = 1 <;> simp [hmod, h0, h1, hk0, hk30, show Nat.land 3 2 = 2 by decide, show Nat.land 3 1 = 1 by decide, show Nat.land 3 3 = 3 by decide]
  have hFper : ∀ k, 4 ≤ k → P2656662562628600616.f1 k = P2656662562628600616.f1 (k - 3) := by
    intro k hk
    rw [hf k, hf (k - 3)]
    have hmod : (k - 3) % 3 = k % 3 := by omega
    have hk0 : k ≠ 0 := by omega
    have hk30 : k - 3 ≠ 0 := by omega
    by_cases h0 : k % 3 = 0 <;> by_cases h1 : k % 3 = 1 <;> simp [hmod, h0, h1, hk0, hk30]
  have hB0 : P2974273248751901373.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hB1 : P2974273248751901373.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hB2 : P2974273248751901373.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hB3 : P2974273248751901373.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hBrec : ∀ n, 4 ≤ n → P2974273248751901373.a n = P2974273248751901373.a (n - 1) + P2974273248751901373.a (n - 3) - P2974273248751901373.a (n - 4) := by
    intro n hn
    have hlen : ([2, 4, 5, 8] : List ℤ).length = 4 := rfl
    have hstep := SequenceMachineLib.rec_of_le ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([2, 4, 5, 8] : List ℤ).length ≤ n by omega)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P2974273248751901373.a, h1, h3, h4] using hstep
  have hAsucc : ∀ m, P2656662562628600616.a (m + 1) = P2656662562628600616.a m + P2656662562628600616.f1 (m + 1) := by
    intro m
    simp [P2656662562628600616.a, Finset.sum_range_succ]
  have key : ∀ n, (P2656662562628600616.a n : ℤ) = P2974273248751901373.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [P2656662562628600616.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have h1n : P2656662562628600616.a n = P2656662562628600616.a (n - 1) + P2656662562628600616.f1 n := by
          have h := hAsucc (n - 1)
          have e : n - 1 + 1 = n := by omega
          rw [e] at h
          exact h
        have h3n : P2656662562628600616.a (n - 3) = P2656662562628600616.a (n - 4) + P2656662562628600616.f1 (n - 3) := by
          have h := hAsucc (n - 4)
          have e : n - 4 + 1 = n - 3 := by omega
          rw [e] at h
          exact h
        rw [hFper n hn4] at h1n
        have hc1 : (P2656662562628600616.a n : ℤ) = (P2656662562628600616.a (n - 1) : ℤ) + (P2656662562628600616.f1 (n - 3) : ℤ) := by exact_mod_cast h1n
        have hc2 : (P2656662562628600616.a (n - 3) : ℤ) = (P2656662562628600616.a (n - 4) : ℤ) + (P2656662562628600616.f1 (n - 3) : ℤ) := by exact_mod_cast h3n
        rw [hBrec n hn4, ← ih1, ← ih3, ← ih4]
        linarith
  intro n
  simpa [A047261] using key n
