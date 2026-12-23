import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `filter[2*n, (#%3)!]` -/
theorem A047233.P16262429592996508507.correct : A047233.P16262429592996508507.Spec := by
  intro n
  have hf1 : ∀ m : ℕ, P16262429592996508507.f1 m = 2 * m := by
    intro m
    simp only [P16262429592996508507.f1, SequenceMachineLib.memo_apply]
  have hp : ∀ m : ℕ, (Nat.factorial (P16262429592996508507.f1 m % 3) = 1) ↔ (m % 3 = 0 ∨ m % 3 = 2) := by
    intro m
    rw [hf1 m]
    have hmod : (2 * m) % 3 = (2 * (m % 3)) % 3 := by simp [Nat.mul_mod]
    have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hcases with h | h | h
    · rw [hmod, h]; decide
    · rw [hmod, h]; decide
    · rw [hmod, h]; decide
  have hp0 : ∀ k : ℕ, Nat.factorial (P16262429592996508507.f1 (3 * k) % 3) = 1 := by
    intro k
    exact (hp _).2 (Or.inl (by omega))
  have hp1 : ∀ k : ℕ, ¬ (Nat.factorial (P16262429592996508507.f1 (3 * k + 1) % 3) = 1) := by
    intro k hk
    have h := (hp _).1 hk
    omega
  have hp2 : ∀ k : ℕ, Nat.factorial (P16262429592996508507.f1 (3 * k + 2) % 3) = 1 := by
    intro k
    exact (hp _).2 (Or.inr (by omega))
  have hp2s : ∀ k : ℕ, Nat.factorial (P16262429592996508507.f1 ((3 * k + 1) + 1) % 3) = 1 := by
    intro k
    exact (hp _).2 (Or.inr (by omega))
  have hcount : ∀ k : ℕ, Nat.count (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (3 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by ring
      rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      simp [hp0 k, hp1 k, hp2s k] <;> omega
  have hcount2 : ∀ k : ℕ, Nat.count (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (3 * k + 2) = 2 * k + 1 := by
    intro k
    have e : 3 * k + 2 = (3 * k + 1) + 1 := by ring
    rw [e, Nat.count_succ, Nat.count_succ, hcount k]
    simp [hp0 k, hp1 k] <;> omega
  have hb0 : A047233.P16963656262737619274.a 0 = 0 := by
    simp only [A047233.P16963656262737619274.a]
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by norm_num)
    simpa using h
  have hb_succ : ∀ n : ℕ, A047233.P16963656262737619274.a (n + 1) = 6 * ((n : ℤ) + 2) - A047233.P16963656262737619274.a n - 8 := by
    intro n
    simp only [A047233.P16963656262737619274.a]
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := n + 1) (Nat.le_add_left 1 n)
    rw [h]
    simp <;> push_cast <;> ring
  have hb_even_odd : ∀ k : ℕ, A047233.P16963656262737619274.a (2 * k) = 6 * (k : ℤ) ∧ A047233.P16963656262737619274.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · have h := hb_succ 0
        rw [hb0] at h
        simpa using h
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047233.P16963656262737619274.a (2 * (k + 1)) = 6 * (((k + 1 : ℕ)) : ℤ) := by
        have hstep := hb_succ (2 * k + 1)
        rw [ih1] at hstep
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e]
        omega
      constructor
      · exact heven
      · have hstep := hb_succ (2 * (k + 1))
        rw [heven] at hstep
        omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h
    · exact ⟨n / 2, Or.inl (by omega)⟩
    · exact ⟨n / 2, Or.inr (by omega)⟩
  rcases hk with rfl | rfl
  · have hmain : Nat.nth (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (2 * k) = 3 * k := by
      have hnt : Nat.nth (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (Nat.count (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (3 * k)) = 3 * k :=
        Nat.nth_count (hp0 k)
      rw [hcount k] at hnt
      exact hnt
    have ha : P16262429592996508507.a (2 * k) = 6 * k := by
      simp only [P16262429592996508507.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      rw [hmain, hf1]
      ring
    have hRHS : A047233 (2 * k + 1) = A047233.P16963656262737619274.a (2 * k) := rfl
    rw [hRHS, ha, (hb_even_odd k).1]
    push_cast <;> ring
  · have hmain : Nat.nth (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (2 * k + 1) = 3 * k + 2 := by
      have hnt : Nat.nth (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (Nat.count (fun j => Nat.factorial (P16262429592996508507.f1 j % 3) = 1) (3 * k + 2)) = 3 * k + 2 :=
        Nat.nth_count (hp2 k)
      rw [hcount2 k] at hnt
      exact hnt
    have ha : P16262429592996508507.a (2 * k + 1) = 6 * k + 4 := by
      simp only [P16262429592996508507.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      rw [hmain, hf1]
      ring
    have hRHS : A047233 (2 * k + 1 + 1) = A047233.P16963656262737619274.a (2 * k + 1) := rfl
    rw [hRHS, ha, (hb_even_odd k).2]
    push_cast <;> ring
