import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=2, a(1)=2, a(2)=1, a(3)=3` -/
theorem A047261.P9875844033261550598.correct : A047261.P9875844033261550598.Spec := by
  have hf0 : P9875844033261550598.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P9875844033261550598.f1] using h
  have hf1 : P9875844033261550598.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P9875844033261550598.f1] using h
  have hf2 : P9875844033261550598.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P9875844033261550598.f1] using h
  have hf3 : P9875844033261550598.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P9875844033261550598.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P9875844033261550598.f1 k = SequenceMachineLib.digitalRoot (P9875844033261550598.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P9875844033261550598.f1, hlt] using h
  have hmem : ∀ k, P9875844033261550598.f1 k = 1 ∨ P9875844033261550598.f1 k = 2 ∨ P9875844033261550598.f1 k = 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        rw [hFrec k hk4]
        rcases ih (k - 3) (by omega) with h | h | h <;> rw [h] <;> decide
  have hperiodic : ∀ k, 4 ≤ k → P9875844033261550598.f1 k = P9875844033261550598.f1 (k - 3) := by
    intro k hk
    rw [hFrec k hk]
    rcases hmem (k - 3) with h | h | h <;> rw [h] <;> decide
  have hb0 : A047261.P2974273248751901373.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047261.P2974273248751901373.a] using h
  have hb1 : A047261.P2974273248751901373.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047261.P2974273248751901373.a] using h
  have hb2 : A047261.P2974273248751901373.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047261.P2974273248751901373.a] using h
  have hb3 : A047261.P2974273248751901373.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047261.P2974273248751901373.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047261.P2974273248751901373.a k = A047261.P2974273248751901373.a (k - 1) + A047261.P2974273248751901373.a (k - 3) - A047261.P2974273248751901373.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 3 < k := by omega
    have h3 : k - 4 < k := by omega
    simpa [A047261.P2974273248751901373.a, h1, h2, h3] using h
  have hA_apply : ∀ n, P9875844033261550598.a n = ∑ j ∈ Finset.range (n + 1), P9875844033261550598.f1 j := by
    intro n
    simp [P9875844033261550598.a]
  have hAstep : ∀ n, 1 ≤ n → (P9875844033261550598.a n : ℤ) = (P9875844033261550598.a (n - 1) : ℤ) + (P9875844033261550598.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0n : P9875844033261550598.a 0 = 2 := by
    simp [hA_apply, hf0]
  have ha1n : P9875844033261550598.a 1 = 4 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have ha2n : P9875844033261550598.a 2 = 5 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3n : P9875844033261550598.a 3 = 8 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha0 : (P9875844033261550598.a 0 : ℤ) = 2 := by simp [ha0n]
  have ha1 : (P9875844033261550598.a 1 : ℤ) = 4 := by simp [ha1n]
  have ha2 : (P9875844033261550598.a 2 : ℤ) = 5 := by simp [ha2n]
  have ha3 : (P9875844033261550598.a 3 : ℤ) = 8 := by simp [ha3n]
  have hmain : ∀ n, (P9875844033261550598.a n : ℤ) = A047261.P2974273248751901373.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have h1 := hAstep n (by omega)
        have h2 := hAstep (n - 3) (by omega)
        have e44 : n - 3 - 1 = n - 4 := by omega
        rw [e44] at h2
        have hf_eq : (P9875844033261550598.f1 n : ℤ) = (P9875844033261550598.f1 (n - 3) : ℤ) := by
          exact_mod_cast hperiodic n hn4
        rw [hBrec n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega), h1, hf_eq, h2]
        ring
  intro n
  simpa [A047261] using hmain n
