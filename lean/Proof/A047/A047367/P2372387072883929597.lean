import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047367.P2372387072883929597.correct : A047367.P2372387072883929597.Spec := by
  intro n
  have hf0 : P2372387072883929597.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by decide)
    simpa [P2372387072883929597.f1] using h
  have hf1 : P2372387072883929597.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by decide)
    simpa [P2372387072883929597.f1] using h
  have hf2 : P2372387072883929597.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by decide)
    simpa [P2372387072883929597.f1] using h
  have hf3 : P2372387072883929597.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by decide)
    simpa [P2372387072883929597.f1] using h
  have hf4 : P2372387072883929597.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by decide)
    simpa [P2372387072883929597.f1] using h
  have hf5 : P2372387072883929597.f1 5 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by decide)
    simpa [P2372387072883929597.f1] using h
  have hf_formula : ∀ n, 1 ≤ n →
      P2372387072883929597.f1 n = if n % 5 = 0 ∨ n % 5 = 2 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1
      by_cases hn6 : n < 6
      · interval_cases n <;> simp [hf1, hf2, hf3, hf4, hf5]
      · have hrec : P2372387072883929597.f1 n =
            P2372387072883929597.f1 (n - 5) ^ P2372387072883929597.f1 (n - 1) := by
          have h5lt : n - 5 < n := by omega
          have h1lt : n - 1 < n := by omega
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 1, 1, 2] : List ℕ)
            (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := n) (by
            show 6 ≤ n
            omega)
          simpa [P2372387072883929597.f1, h5lt, h1lt] using h
        rw [hrec, ih (n - 5) (by omega) (by omega), ih (n - 1) (by omega) (by omega)]
        by_cases hc : n % 5 = 0 ∨ n % 5 = 2
        · have hc5 : (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 := by omega
          have hc1 : ¬((n - 1) % 5 = 0 ∨ (n - 1) % 5 = 2) := by omega
          simp [hc, hc5, hc1]
        · have hc5 : ¬((n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2) := by omega
          simp [hc, hc5]
  have hsum : ∀ n, ((∑ j ∈ Finset.range (n + 1), P2372387072883929597.f1 j) : ℤ) =
      ⌊(7 * (n : ℚ) + 1) / 5⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;>
          simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4] <;>
          symm <;> rw [Int.floor_eq_iff] <;> constructor <;> norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hm := ih m (by omega)
        have h5 : P2372387072883929597.f1 (m + 1) + P2372387072883929597.f1 (m + 2) +
            P2372387072883929597.f1 (m + 3) + P2372387072883929597.f1 (m + 4) +
            P2372387072883929597.f1 (m + 5) = 7 := by
          rw [hf_formula (m + 1) (by omega), hf_formula (m + 2) (by omega),
            hf_formula (m + 3) (by omega), hf_formula (m + 4) (by omega),
            hf_formula (m + 5) (by omega)]
          have r2 : (m + 2) % 5 = ((m + 1) % 5 + 1) % 5 := by omega
          have r3 : (m + 3) % 5 = ((m + 1) % 5 + 2) % 5 := by omega
          have r4 : (m + 4) % 5 = ((m + 1) % 5 + 3) % 5 := by omega
          have r5 : (m + 5) % 5 = ((m + 1) % 5 + 4) % 5 := by omega
          have hmod : (m + 1) % 5 = 0 ∨ (m + 1) % 5 = 1 ∨ (m + 1) % 5 = 2 ∨
              (m + 1) % 5 = 3 ∨ (m + 1) % 5 = 4 := by omega
          rcases hmod with h | h | h | h | h <;> rw [r2, r3, r4, r5, h] <;> simp <;> norm_num
        have h5int : (P2372387072883929597.f1 (m + 1) : ℤ) +
            (P2372387072883929597.f1 (m + 2) : ℤ) +
            (P2372387072883929597.f1 (m + 3) : ℤ) +
            (P2372387072883929597.f1 (m + 4) : ℤ) +
            (P2372387072883929597.f1 (m + 5) : ℤ) = 7 := by
          have hcast : ((P2372387072883929597.f1 (m + 1) +
              P2372387072883929597.f1 (m + 2) +
              P2372387072883929597.f1 (m + 3) +
              P2372387072883929597.f1 (m + 4) +
              P2372387072883929597.f1 (m + 5) : ℕ) : ℤ) = 7 := by
            exact_mod_cast h5
          push_cast at hcast
          exact hcast
        have hsplit : (∑ j ∈ Finset.range (m + 5 + 1), (P2372387072883929597.f1 j : ℤ)) =
            (∑ j ∈ Finset.range (m + 1), (P2372387072883929597.f1 j : ℤ)) +
              ((P2372387072883929597.f1 (m + 1) : ℤ) +
                (P2372387072883929597.f1 (m + 2) : ℤ) +
                (P2372387072883929597.f1 (m + 3) : ℤ) +
                (P2372387072883929597.f1 (m + 4) : ℤ) +
                (P2372387072883929597.f1 (m + 5) : ℤ)) := by
          simp only [show m + 5 + 1 = m + 1 + 1 + 1 + 1 + 1 + 1 by ring,
            Finset.sum_range_succ]
          ring
        have hfloor : ⌊(7 * ((m + 5 : ℕ) : ℚ) + 1) / 5⌋ =
            ⌊(7 * (m : ℚ) + 1) / 5⌋ + 7 := by
          have e : (7 * ((m + 5 : ℕ) : ℚ) + 1) / 5 =
              (7 * (m : ℚ) + 1) / 5 + ((7 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [e, Int.floor_add_intCast]
        rw [hsplit, h5int, hfloor, hm]
  simp only [P2372387072883929597.a, A047367, A047367.P229363764808022562.a,
    SequenceMachineLib.memo_apply]
  rw [show n + 1 - 1 = n by omega]
  push_cast
  exact hsum n
