import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[1-((1-n)%4)%3]` -/
theorem A047283.P9762575927450476093.correct : A047283.P9762575927450476093.Spec := by
  have hf0 : A047283.P9762575927450476093.f1 0 = 0 := by
    simp only [A047283.P9762575927450476093.f1, SequenceMachineLib.memo_apply]
    decide
  have hf1 : A047283.P9762575927450476093.f1 1 = 1 := by
    simp only [A047283.P9762575927450476093.f1, SequenceMachineLib.memo_apply]
    decide
  have hf2 : A047283.P9762575927450476093.f1 2 = 2 := by
    simp only [A047283.P9762575927450476093.f1, SequenceMachineLib.memo_apply]
    decide
  have hf3 : A047283.P9762575927450476093.f1 3 = 3 := by
    simp only [A047283.P9762575927450476093.f1, SequenceMachineLib.memo_apply]
    decide
  have hf4 : A047283.P9762575927450476093.f1 4 = 1 := by
    simp only [A047283.P9762575927450476093.f1, SequenceMachineLib.memo_apply]
    decide
  have hin : ∀ k : ℕ, Int.tmod (-(k : ℤ)) 4 = -(((k % 4 : ℕ) : ℤ)) := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rfl
  have hf_eq : ∀ k : ℕ, A047283.P9762575927450476093.f1 (k + 1) =
      1 - Int.tmod (-(((k % 4 : ℕ) : ℤ))) 3 := by
    intro k
    simp only [A047283.P9762575927450476093.f1, SequenceMachineLib.memo_apply]
    have hcast : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by
      push_cast
      ring
    rw [hcast]
    have hsub : (1 : ℤ) - ((k : ℤ) + 1) = -(k : ℤ) := by ring
    rw [hsub, hin k]
  have hfper : ∀ n : ℕ, 1 ≤ n →
      A047283.P9762575927450476093.f1 (n + 4) =
        A047283.P9762575927450476093.f1 n := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    have hk4 : k + 1 + 4 = (k + 4) + 1 := by ring
    rw [hk4, hf_eq (k + 4), hf_eq k]
    have hm : (k + 4) % 4 = k % 4 := by omega
    rw [hm]
  have hSsucc : ∀ n : ℕ, A047283.P9762575927450476093.a (n + 1) =
      A047283.P9762575927450476093.a n +
        A047283.P9762575927450476093.f1 (n + 1) := by
    intro n
    simp only [A047283.P9762575927450476093.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have hS0 : A047283.P9762575927450476093.a 0 = 0 := by
    simp only [A047283.P9762575927450476093.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact hf0
  have hS1 : A047283.P9762575927450476093.a 1 = 1 := by
    simpa [hS0, hf1] using hSsucc 0
  have hS2 : A047283.P9762575927450476093.a 2 = 3 := by
    simpa [hS1, hf2] using hSsucc 1
  have hS3 : A047283.P9762575927450476093.a 3 = 6 := by
    simpa [hS2, hf3] using hSsucc 2
  have hS4 : A047283.P9762575927450476093.a 4 = 7 := by
    simpa [hS3, hf4] using hSsucc 3
  have hB0 : A047283.P17203923763404339811.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hB1 : A047283.P17203923763404339811.a 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hB2 : A047283.P17203923763404339811.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hB3 : A047283.P17203923763404339811.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hB4 : A047283.P17203923763404339811.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hBstep : ∀ n : ℕ, 5 ≤ n →
      A047283.P17203923763404339811.a n =
        A047283.P17203923763404339811.a (n - 1) +
          A047283.P17203923763404339811.a (n - 4) -
            A047283.P17203923763404339811.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 3, 6, 7] : List ℤ).length ≤ n := by
      show 5 ≤ n
      exact hn
    have h := SequenceMachineLib.rec_of_le [0, 1, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simp only [A047283.P17203923763404339811.a]
    rw [h]
    simp [h1, h4, h5]
  have key : ∀ n : ℕ, A047283.P9762575927450476093.a n =
      A047283.P17203923763404339811.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          simp [hS0, hS1, hS2, hS3, hS4, hB0, hB1, hB2, hB3, hB4]
      · have hn5 : 5 ≤ n := by omega
        have hSn : A047283.P9762575927450476093.a n =
            A047283.P9762575927450476093.a (n - 1) +
              A047283.P9762575927450476093.f1 n := by
          have h := hSsucc (n - 1)
          have e : n - 1 + 1 = n := by omega
          rw [e] at h
          exact h
        have hS4step : A047283.P9762575927450476093.a (n - 4) =
            A047283.P9762575927450476093.a (n - 5) +
              A047283.P9762575927450476093.f1 (n - 4) := by
          have h := hSsucc (n - 5)
          have e : n - 5 + 1 = n - 4 := by omega
          rw [e] at h
          exact h
        have hfEq : A047283.P9762575927450476093.f1 n =
            A047283.P9762575927450476093.f1 (n - 4) := by
          have h := hfper (n - 4) (by omega)
          have e : n - 4 + 4 = n := by omega
          rw [e] at h
          exact h
        rw [hSn, hBstep n hn5, ← ih (n - 1) (by omega),
          ← ih (n - 4) (by omega), ← ih (n - 5) (by omega), hS4step, hfEq]
        ring
  intro n
  simpa [A047283] using key n
