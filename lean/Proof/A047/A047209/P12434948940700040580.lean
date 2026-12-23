import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n-1+n)/5]` -/
theorem A047209.P12434948940700040580.correct : A047209.P12434948940700040580.Spec := by
  intro n
  have hf1 : ∀ j, P12434948940700040580.f1 j = (((j : ℤ) - 1 + (j : ℤ) : ℚ) / 5) := by
    intro j
    simp only [P12434948940700040580.f1, SequenceMachineLib.memo_apply]
  have hnth_general : ∀ j0 : ℕ, (n : ℚ) < P12434948940700040580.f1 j0 →
      (∀ j, j < j0 → ¬ (n : ℚ) < P12434948940700040580.f1 j) →
      P12434948940700040580.a n = j0 := by
    intro j0 hp hpmin
    have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ (n : ℚ) < P12434948940700040580.f1 j) →
        Nat.count (fun j => (n : ℚ) < P12434948940700040580.f1 j) m = 0 := by
      intro m
      induction m with
      | zero =>
          intro _
          simp
      | succ m ih =>
          intro h
          have hm : ¬ (n : ℚ) < P12434948940700040580.f1 m := h m (by omega)
          have ih' := ih (fun j hj => h j (by omega))
          simp [Nat.count_succ, ih', hm]
    have hcount := hcount_zero j0 hpmin
    have hnth : Nat.nth (fun j => (n : ℚ) < P12434948940700040580.f1 j) 0 = j0 := by
      have h := Nat.nth_count (p := fun j => (n : ℚ) < P12434948940700040580.f1 j) hp
      rw [hcount] at h
      exact h
    simp only [P12434948940700040580.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hb0 : A047209.P980479515713272986.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4] (fun n a => a (n - 2) + 5) (n := 0) (by decide)
    simpa [A047209.P980479515713272986.a] using h
  have hb1 : A047209.P980479515713272986.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4] (fun n a => a (n - 2) + 5) (n := 1) (by decide)
    simpa [A047209.P980479515713272986.a] using h
  have hb_step : ∀ m, 2 ≤ m →
      A047209.P980479515713272986.a m = A047209.P980479515713272986.a (m - 2) + 5 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [1, 4] (fun n a => a (n - 2) + 5) (n := m) (by simpa using hm)
    have hlt : m - 2 < m := by omega
    simp only [A047209.P980479515713272986.a]
    rw [h]
    simp [hlt]
  have hpair : ∀ k, A047209.P980479515713272986.a (2 * k) = 5 * k + 1 ∧
      A047209.P980479515713272986.a (2 * k + 1) = 5 * k + 4 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩ <;> simp [hb0, hb1]
    | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        constructor
        · show A047209.P980479515713272986.a (2 * (k + 1)) = 5 * (k + 1) + 1
          have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [e1, hb_step (2 * k + 2) (by omega), show 2 * k + 2 - 2 = 2 * k by omega, ih1]
          ring
        · show A047209.P980479515713272986.a (2 * (k + 1) + 1) = 5 * (k + 1) + 4
          have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
          rw [e2, hb_step (2 * k + 3) (by omega), show 2 * k + 3 - 2 = 2 * k + 1 by omega, ih2]
          ring
  have hRHS : A047209 (n + 1) = (A047209.P980479515713272986.a n : ℤ) := by
    simp only [A047209]
    rw [show n + 1 - 1 = n by omega]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    have hb : A047209.P980479515713272986.a n = 5 * k + 1 := by
      rw [hn]
      exact (hpair k).1
    have hnq : (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hn
    have hp : (n : ℚ) < P12434948940700040580.f1 (5 * k + 1) := by
      rw [hf1 (5 * k + 1), hnq]
      push_cast
      linarith
    have hpmin : ∀ j, j < 5 * k + 1 → ¬ (n : ℚ) < P12434948940700040580.f1 j := by
      intro j hj hlt
      have hjle : j ≤ 5 * k := by omega
      have hjq : (j : ℚ) ≤ 5 * (k : ℚ) := by exact_mod_cast hjle
      rw [hf1 j, hnq] at hlt
      push_cast at hlt
      linarith
    have hnth_eq := hnth_general (5 * k + 1) hp hpmin
    rw [hnth_eq, hRHS, hb]
  · have hn : n = 2 * k + 1 := by omega
    have hb : A047209.P980479515713272986.a n = 5 * k + 4 := by
      rw [hn]
      exact (hpair k).2
    have hnq : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hn
    have hp : (n : ℚ) < P12434948940700040580.f1 (5 * k + 4) := by
      rw [hf1 (5 * k + 4), hnq]
      push_cast
      linarith
    have hpmin : ∀ j, j < 5 * k + 4 → ¬ (n : ℚ) < P12434948940700040580.f1 j := by
      intro j hj hlt
      have hjle : j ≤ 5 * k + 3 := by omega
      have hjq : (j : ℚ) ≤ 5 * (k : ℚ) + 3 := by exact_mod_cast hjle
      rw [hf1 j, hnq] at hlt
      push_cast at hlt
      linarith
    have hnth_eq := hnth_general (5 * k + 4) hp hpmin
    rw [hnth_eq, hRHS, hb]
