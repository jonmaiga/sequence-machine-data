import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(n%6, 5)]+n` -/
theorem A047303.P574172267771837737.correct : A047303.P574172267771837737.Spec := by
  intro n
  have hf : ∀ j : ℕ, P574172267771837737.f1 j = Nat.choose (j % 6) 5 := by
    intro j
    simp [P574172267771837737.f1]
  have ha : ∀ m : ℕ, P574172267771837737.a m =
      (∑ j ∈ Finset.range (m + 1), P574172267771837737.f1 j) + m := by
    intro m
    simp [P574172267771837737.a]
  have hdiff_nat : ∀ k : ℕ, 1 ≤ k →
      P574172267771837737.a k =
        P574172267771837737.a (k - 1) + P574172267771837737.f1 k + 1 := by
    intro k hk
    rw [ha k, ha (k - 1)]
    have hk1 : k - 1 + 1 = k := by omega
    rw [Finset.sum_range_succ, hk1]
    omega
  have hper : ∀ m : ℕ, 6 ≤ m →
      P574172267771837737.f1 (m - 6) = P574172267771837737.f1 m := by
    intro m hm
    rw [hf (m - 6), hf m]
    have hmod : (m - 6) % 6 = m % 6 := by omega
    rw [hmod]
  have hseed0 : P14416991591289247689.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 0) (by decide)
    simpa [P14416991591289247689.a] using h
  have hseed1 : P14416991591289247689.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 1) (by decide)
    simpa [P14416991591289247689.a] using h
  have hseed2 : P14416991591289247689.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 2) (by decide)
    simpa [P14416991591289247689.a] using h
  have hseed3 : P14416991591289247689.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 3) (by decide)
    simpa [P14416991591289247689.a] using h
  have hseed4 : P14416991591289247689.a 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 4) (by decide)
    simpa [P14416991591289247689.a] using h
  have hseed5 : P14416991591289247689.a 5 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 5) (by decide)
    simpa [P14416991591289247689.a] using h
  have hseed6 : P14416991591289247689.a 6 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 6) (by decide)
    simpa [P14416991591289247689.a] using h
  have H : ∀ m : ℕ, (P574172267771837737.a m : ℤ) =
      P14416991591289247689.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hlt : m < 7
    · interval_cases m <;>
        simp only [hseed0, hseed1, hseed2, hseed3, hseed4, hseed5, hseed6] <;> decide
    · have h7 : 7 ≤ m := by omega
      have hrec : P14416991591289247689.a m =
          P14416991591289247689.a (m - 1) + P14416991591289247689.a (m - 6) -
            P14416991591289247689.a (m - 7) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 2, 3, 4, 6, 7]
          (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := m)
          (by simpa using h7)
        have hm1 : m - 1 < m := by omega
        have hm6 : m - 6 < m := by omega
        have hm7 : m - 7 < m := by omega
        simpa [P14416991591289247689.a, hm1, hm6, hm7] using h
      rw [hrec, ← ih (m - 1) (by omega), ← ih (m - 6) (by omega),
        ← ih (m - 7) (by omega)]
      have d1 := hdiff_nat m (by omega)
      have d6 := hdiff_nat (m - 6) (by omega)
      have e6 : m - 6 - 1 = m - 7 := by omega
      rw [e6] at d6
      have hp := hper m (by omega)
      have d1z : (P574172267771837737.a m : ℤ) =
          (P574172267771837737.a (m - 1) : ℤ) +
            (P574172267771837737.f1 m : ℤ) + 1 := by
        exact_mod_cast d1
      have d6z : (P574172267771837737.a (m - 6) : ℤ) =
          (P574172267771837737.a (m - 7) : ℤ) +
            (P574172267771837737.f1 (m - 6) : ℤ) + 1 := by
        exact_mod_cast d6
      have hpz : (P574172267771837737.f1 (m - 6) : ℤ) =
          (P574172267771837737.f1 m : ℤ) := by
        exact_mod_cast hp
      omega
  simpa [A047303] using H n
