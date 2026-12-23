import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1, a(4)=2` -/
theorem A047377.P13386327297566879449.correct : A047377.P13386327297566879449.Spec := by
  intro n
  have hf0 : P13386327297566879449.f1 0 = 0 := by
    have hlen : (0 : ℕ) < ([0, 1, 3, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 0) hlen
    simpa [P13386327297566879449.f1] using h
  have hf1 : P13386327297566879449.f1 1 = 1 := by
    have hlen : (1 : ℕ) < ([0, 1, 3, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 1) hlen
    simpa [P13386327297566879449.f1] using h
  have hf2 : P13386327297566879449.f1 2 = 3 := by
    have hlen : (2 : ℕ) < ([0, 1, 3, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 2) hlen
    simpa [P13386327297566879449.f1] using h
  have hf3 : P13386327297566879449.f1 3 = 1 := by
    have hlen : (3 : ℕ) < ([0, 1, 3, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 3) hlen
    simpa [P13386327297566879449.f1] using h
  have hf4 : P13386327297566879449.f1 4 = 2 := by
    have hlen : (4 : ℕ) < ([0, 1, 3, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := 4) hlen
    simpa [P13386327297566879449.f1] using h
  have hper : ∀ k : ℕ, 1 ≤ k → P13386327297566879449.f1 (k + 4) = P13386327297566879449.f1 k := by
    intro k hk
    have hlen : ([0, 1, 3, 1, 2] : List ℕ).length ≤ k + 4 := by
      show 5 ≤ k + 4
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 3, 1, 2] (fun n f1 => f1 (n - 4)) (n := k + 4) hlen
    have hklt : k < k + 4 := by omega
    simpa [P13386327297566879449.f1, hklt] using h
  have hblock : ∀ m : ℕ, P13386327297566879449.f1 (m + 1) + P13386327297566879449.f1 (m + 2) + P13386327297566879449.f1 (m + 3) + P13386327297566879449.f1 (m + 4) = 7 := by
    intro m
    induction m with
    | zero =>
      norm_num [hf1, hf2, hf3, hf4]
    | succ m ih =>
      have hp : P13386327297566879449.f1 (m + 5) = P13386327297566879449.f1 (m + 1) := hper (m + 1) (by omega)
      show P13386327297566879449.f1 (m + 2) + P13386327297566879449.f1 (m + 3) + P13386327297566879449.f1 (m + 4) + P13386327297566879449.f1 (m + 5) = 7
      omega
  have hsum : ∀ n : ℕ, (↑(∑ j ∈ Finset.range (n + 1), P13386327297566879449.f1 j) : ℤ) = (n + 1 : ℤ) + ⌊(n : ℚ) / 2⌋ + ⌊((n : ℤ) - 2 : ℚ) / 4⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ihm := ih m (by omega)
        have hstep_nat : (∑ j ∈ Finset.range (m + 4 + 1), P13386327297566879449.f1 j) = (∑ j ∈ Finset.range (m + 1), P13386327297566879449.f1 j) + 7 := by
          have hb := hblock m
          simp only [Finset.sum_range_succ]
          omega
        have hstep_int : (↑(∑ j ∈ Finset.range (m + 4 + 1), P13386327297566879449.f1 j) : ℤ) = (↑(∑ j ∈ Finset.range (m + 1), P13386327297566879449.f1 j) : ℤ) + 7 := by
          rw [hstep_nat] <;> push_cast <;> ring
        have hfloor2 : ⌊((m + 4 : ℕ) : ℚ) / 2⌋ = ⌊(m : ℚ) / 2⌋ + 2 := by
          have h_eq : ((m + 4 : ℕ) : ℚ) / 2 = (m : ℚ) / 2 + ((2 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [h_eq, Int.floor_add_intCast]
        have hfloor4 : ⌊(((m + 4 : ℕ) : ℤ) - 2 : ℚ) / 4⌋ = ⌊((m : ℤ) - 2 : ℚ) / 4⌋ + 1 := by
          have h_eq : (((m + 4 : ℕ) : ℤ) - 2 : ℚ) / 4 = ((m : ℤ) - 2 : ℚ) / 4 + ((1 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [h_eq, Int.floor_add_intCast]
        rw [hstep_int, hfloor2, hfloor4, ihm] <;> push_cast <;> ring
  have ha : (P13386327297566879449.a n : ℤ) = (↑(∑ j ∈ Finset.range (n + 1), P13386327297566879449.f1 j) : ℤ) := by
    simp only [P13386327297566879449.a, SequenceMachineLib.memo_apply]
  rw [ha, hsum n]
  simp only [A047377, A047377.P13747638712742402340.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel] <;> push_cast <;> ring
