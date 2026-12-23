import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, a(n-3))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=2` -/
theorem A047231.P566953744072048504.correct : A047231.P566953744072048504.Spec := by
  show ∀ n, (A047231.P566953744072048504.a n : ℤ) = A047231 (n + 1)
  have hf0 : A047231.P566953744072048504.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (0 : ℕ) < ([0, 3, 1, 2] : List ℕ).length by decide)
    simpa [A047231.P566953744072048504.f1] using h
  have hf1 : A047231.P566953744072048504.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (1 : ℕ) < ([0, 3, 1, 2] : List ℕ).length by decide)
    simpa [A047231.P566953744072048504.f1] using h
  have hf2 : A047231.P566953744072048504.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (2 : ℕ) < ([0, 3, 1, 2] : List ℕ).length by decide)
    simpa [A047231.P566953744072048504.f1] using h
  have hf3 : A047231.P566953744072048504.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (3 : ℕ) < ([0, 3, 1, 2] : List ℕ).length by decide)
    simpa [A047231.P566953744072048504.f1] using h
  have hfrec : ∀ k, 4 ≤ k → A047231.P566953744072048504.f1 k = Nat.land 3 (A047231.P566953744072048504.f1 (k - 3)) := by
    intro k hk
    have hstep := SequenceMachineLib.rec_of_le ([0, 3, 1, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show ([0, 3, 1, 2] : List ℕ).length ≤ k by omega)
    have hlt : k - 3 < k := by omega
    simpa [A047231.P566953744072048504.f1, hlt] using hstep
  have hQ : ∀ k, A047231.P566953744072048504.f1 k ≤ 3 ∧ (4 ≤ k → A047231.P566953744072048504.f1 k = A047231.P566953744072048504.f1 (k - 3)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hb3 := (ih (k - 3) (by omega)).1
        have hland : Nat.land 3 (A047231.P566953744072048504.f1 (k - 3)) = A047231.P566953744072048504.f1 (k - 3) := by
          have hcases : A047231.P566953744072048504.f1 (k - 3) = 0 ∨ A047231.P566953744072048504.f1 (k - 3) = 1 ∨ A047231.P566953744072048504.f1 (k - 3) = 2 ∨ A047231.P566953744072048504.f1 (k - 3) = 3 := by omega
          rcases hcases with h | h | h | h <;> rw [h] <;> decide
        refine ⟨?_, ?_⟩
        · rw [hfrec k hk4, hland]
          exact hb3
        · intro _
          rw [hfrec k hk4, hland]
  have hb0 : A047231.P5841339266927411318.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hb1 : A047231.P5841339266927411318.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hb2 : A047231.P5841339266927411318.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hb3 : A047231.P5841339266927411318.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047231.P5841339266927411318.a] using h
  have hbrec : ∀ k, 4 ≤ k → A047231.P5841339266927411318.a k = A047231.P5841339266927411318.a (k - 1) + A047231.P5841339266927411318.a (k - 3) - A047231.P5841339266927411318.a (k - 4) := by
    intro k hk
    have hstep := SequenceMachineLib.rec_of_le ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 3, 4, 6] : List ℤ).length ≤ k by omega)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047231.P5841339266927411318.a, h1, h3, h4] using hstep
  have ha_succ : ∀ m, A047231.P566953744072048504.a (m + 1) = A047231.P566953744072048504.a m + A047231.P566953744072048504.f1 (m + 1) := by
    intro m
    simp only [A047231.P566953744072048504.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha0 : A047231.P566953744072048504.a 0 = 0 := by
    simp [A047231.P566953744072048504.a, hf0]
  have ha1 : A047231.P566953744072048504.a 1 = 3 := by
    simpa [ha0, hf1] using ha_succ 0
  have ha2 : A047231.P566953744072048504.a 2 = 4 := by
    simpa [ha1, hf2] using ha_succ 1
  have ha3 : A047231.P566953744072048504.a 3 = 6 := by
    simpa [ha2, hf3] using ha_succ 2
  have hmain : ∀ n, (A047231.P566953744072048504.a n : ℤ) = A047231.P5841339266927411318.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have hB := hbrec n hn4
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hper : A047231.P566953744072048504.f1 n = A047231.P566953744072048504.f1 (n - 3) := (hQ n).2 hn4
        have hn1 : A047231.P566953744072048504.a n = A047231.P566953744072048504.a (n - 1) + A047231.P566953744072048504.f1 n := by
          have h := ha_succ (n - 1)
          have e : n - 1 + 1 = n := by omega
          rw [e] at h
          exact h
        have hn3 : A047231.P566953744072048504.a (n - 3) = A047231.P566953744072048504.a (n - 4) + A047231.P566953744072048504.f1 (n - 3) := by
          have h := ha_succ (n - 4)
          have e : n - 4 + 1 = n - 3 := by omega
          rw [e] at h
          exact h
        have e1 : (A047231.P566953744072048504.a n : ℤ) = (A047231.P566953744072048504.a (n - 1) : ℤ) + (A047231.P566953744072048504.f1 n : ℤ) := by exact_mod_cast hn1
        have e3 : (A047231.P566953744072048504.a (n - 3) : ℤ) = (A047231.P566953744072048504.a (n - 4) : ℤ) + (A047231.P566953744072048504.f1 (n - 3) : ℤ) := by exact_mod_cast hn3
        have ep : (A047231.P566953744072048504.f1 n : ℤ) = (A047231.P566953744072048504.f1 (n - 3) : ℤ) := by exact_mod_cast hper
        rw [hB]
        linarith
  intro n
  have h := hmain n
  simpa [A047231] using h
