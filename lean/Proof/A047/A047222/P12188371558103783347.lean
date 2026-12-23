import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)!]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=2` -/
theorem A047222.P12188371558103783347.correct : A047222.P12188371558103783347.Spec := by
  have hf0 : P12188371558103783347.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 0) (by simp)
    simp at h
    exact h
  have hf1 : P12188371558103783347.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 1) (by simp)
    simp at h
    exact h
  have hf2 : P12188371558103783347.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 2) (by simp)
    simp at h
    exact h
  have hf3 : P12188371558103783347.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 3) (by simp)
    simp at h
    exact h
  have hB0 : A047222.P6769316524413247814.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simp at h
    exact h
  have hB1 : A047222.P6769316524413247814.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simp at h
    exact h
  have hB2 : A047222.P6769316524413247814.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simp at h
    exact h
  have hB3 : A047222.P6769316524413247814.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simp at h
    exact h
  have hfstep : ∀ m, P12188371558103783347.f1 (m + 4) = Nat.factorial (P12188371558103783347.f1 (m + 1)) := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([0, 2, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := m + 4) (by simp)
    have e1 : m + 4 - 3 = m + 1 := by omega
    have hlt1 : m + 1 < m + 4 := by omega
    have hlt : m + 4 - 3 < m + 4 := by omega
    simp [e1, hlt1, hlt] at h
    exact h
  have hBstep : ∀ m, A047222.P6769316524413247814.a (m + 4) = A047222.P6769316524413247814.a (m + 3) + A047222.P6769316524413247814.a (m + 1) - A047222.P6769316524413247814.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) (by simp)
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 3 = m + 1 := by omega
    have e3 : m + 4 - 4 = m := by omega
    have hlt3 : m + 3 < m + 4 := by omega
    have hlt1 : m + 1 < m + 4 := by omega
    have hlt0 : m < m + 4 := by omega
    have hlt1' : m + 4 - 1 < m + 4 := by omega
    have hlt2' : m + 4 - 3 < m + 4 := by omega
    have hlt3' : m + 4 - 4 < m + 4 := by omega
    simp [e1, e2, e3, hlt3, hlt1, hlt0, hlt1', hlt2', hlt3'] at h
    exact h
  have hf12 : ∀ n, 1 ≤ n → P12188371558103783347.f1 n = 1 ∨ P12188371558103783347.f1 n = 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hlt : n < 4
      · interval_cases n <;> simp [hf1, hf2, hf3]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        rw [hfstep m]
        rcases ih (m + 1) (by omega) (by omega) with h1 | h2
        · left; rw [h1]; rfl
        · right; rw [h2]; rfl
  have hffix : ∀ m, Nat.factorial (P12188371558103783347.f1 (m + 1)) = P12188371558103783347.f1 (m + 1) := by
    intro m
    rcases hf12 (m + 1) (by omega) with h | h
    · rw [h]; rfl
    · rw [h]; rfl
  have hAsucc : ∀ k, P12188371558103783347.a (k + 1) = P12188371558103783347.a k + P12188371558103783347.f1 (k + 1) := by
    intro k
    simp only [P12188371558103783347.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P12188371558103783347.a 0 = 0 := by
    simp [P12188371558103783347.a, SequenceMachineLib.memo_apply, hf0]
  have ha1 : P12188371558103783347.a 1 = 2 := by
    have h := hAsucc 0
    rw [ha0, hf1] at h
    simpa using h
  have ha2 : P12188371558103783347.a 2 = 3 := by
    have h := hAsucc 1
    rw [ha1, hf2] at h
    simpa using h
  have ha3 : P12188371558103783347.a 3 = 5 := by
    have h := hAsucc 2
    rw [ha2, hf3] at h
    simpa using h
  have hmain : ∀ n, (P12188371558103783347.a n : ℤ) = A047222.P6769316524413247814.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hlt : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have hA : P12188371558103783347.a (m + 4) = P12188371558103783347.a (m + 3) + P12188371558103783347.f1 (m + 4) := by
          have h := hAsucc (m + 3)
          have e : m + 3 + 1 = m + 4 := by omega
          rw [e] at h
          exact h
        have hcast : (P12188371558103783347.a (m + 4) : ℤ) = (P12188371558103783347.a (m + 3) : ℤ) + (P12188371558103783347.f1 (m + 4) : ℤ) := by
          rw [hA]
          push_cast
          ring
        have hf_eq : (P12188371558103783347.f1 (m + 1) : ℤ) = A047222.P6769316524413247814.a (m + 1) - A047222.P6769316524413247814.a m := by
          have hsucc := hAsucc m
          have hint : (P12188371558103783347.a (m + 1) : ℤ) = (P12188371558103783347.a m : ℤ) + (P12188371558103783347.f1 (m + 1) : ℤ) := by
            rw [hsucc]
            push_cast
            ring
          rw [ih1, ih0] at hint
          linarith
        rw [hBstep m, hcast, ih3, hfstep m, hffix m, hf_eq]
        ring
  intro n
  rw [hmain n]
  simp [A047222]
