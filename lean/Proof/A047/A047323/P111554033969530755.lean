import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%n]` with `a(0)=2, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047323.P111554033969530755.correct : A047323.P111554033969530755.Spec := by
  have hf0 : A047323.P111554033969530755.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 1, 3] (fun n f1 => f1 (n - 3) % n) (n := 0) (by simp)
    simpa [A047323.P111554033969530755.f1] using h
  have hf1 : A047323.P111554033969530755.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 1, 3] (fun n f1 => f1 (n - 3) % n) (n := 1) (by simp)
    simpa [A047323.P111554033969530755.f1] using h
  have hf2 : A047323.P111554033969530755.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 1, 3] (fun n f1 => f1 (n - 3) % n) (n := 2) (by simp)
    simpa [A047323.P111554033969530755.f1] using h
  have hf3 : A047323.P111554033969530755.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 1, 3] (fun n f1 => f1 (n - 3) % n) (n := 3) (by simp)
    simpa [A047323.P111554033969530755.f1] using h
  have hb0 : A047323.P3537083881865610159.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047323.P3537083881865610159.a] using h
  have hb1 : A047323.P3537083881865610159.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047323.P3537083881865610159.a] using h
  have hb2 : A047323.P3537083881865610159.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047323.P3537083881865610159.a] using h
  have hb3 : A047323.P3537083881865610159.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047323.P3537083881865610159.a] using h
  have hf_rec_mod : ∀ n : ℕ, 4 ≤ n → A047323.P111554033969530755.f1 n = A047323.P111554033969530755.f1 (n - 3) % n := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [2, 3, 1, 3] (fun n f1 => f1 (n - 3) % n) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [A047323.P111554033969530755.f1, hlt] using h
  have hb_rec : ∀ n : ℕ, 4 ≤ n → A047323.P3537083881865610159.a n = A047323.P3537083881865610159.a (n - 1) + A047323.P3537083881865610159.a (n - 3) - A047323.P3537083881865610159.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2, 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047323.P3537083881865610159.a, h1, h3, h4] using h
  have hf_le : ∀ n : ℕ, A047323.P111554033969530755.f1 n ≤ 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hf3]
      · have hn4 : 4 ≤ n := by omega
        have hmod := hf_rec_mod n hn4
        have hle := ih (n - 3) (by omega)
        rw [hmod]
        exact le_trans (Nat.mod_le _ _) hle
  have hf_eq : ∀ n : ℕ, 4 ≤ n → A047323.P111554033969530755.f1 n = A047323.P111554033969530755.f1 (n - 3) := by
    intro n hn
    rw [hf_rec_mod n hn]
    apply Nat.mod_eq_of_lt
    have hle := hf_le (n - 3)
    omega
  have ha_step : ∀ k : ℕ, 1 ≤ k → A047323.P111554033969530755.a k = A047323.P111554033969530755.a (k - 1) + A047323.P111554033969530755.f1 k := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    simp only [A047323.P111554033969530755.a, SequenceMachineLib.memo_apply]
    rw [hk1, Finset.sum_range_succ]
  have ha0 : A047323.P111554033969530755.a 0 = 2 := by
    simp [A047323.P111554033969530755.a, hf0]
  have ha1 : A047323.P111554033969530755.a 1 = 5 := by
    simp [A047323.P111554033969530755.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : A047323.P111554033969530755.a 2 = 6 := by
    simp [A047323.P111554033969530755.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : A047323.P111554033969530755.a 3 = 9 := by
    simp [A047323.P111554033969530755.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hmain : ∀ n : ℕ, (A047323.P111554033969530755.a n : ℤ) = A047323.P3537083881865610159.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hA : (A047323.P111554033969530755.a n : ℤ) = (A047323.P111554033969530755.a (n - 1) : ℤ) + (A047323.P111554033969530755.f1 n : ℤ) := by
          have h := ha_step n (by omega)
          exact_mod_cast h
        have hA3 : (A047323.P111554033969530755.a (n - 3) : ℤ) = (A047323.P111554033969530755.a (n - 4) : ℤ) + (A047323.P111554033969530755.f1 (n - 3) : ℤ) := by
          have h := ha_step (n - 3) (by omega)
          have e : n - 3 - 1 = n - 4 := by omega
          rw [e] at h
          exact_mod_cast h
        have hfE : (A047323.P111554033969530755.f1 n : ℤ) = (A047323.P111554033969530755.f1 (n - 3) : ℤ) := by
          exact_mod_cast hf_eq n hn4
        have hbE := hb_rec n hn4
        linarith
  intro n
  simpa [A047323] using hmain n
