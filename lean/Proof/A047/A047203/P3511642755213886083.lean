import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(1-n)/5+n]` -/
theorem A047203.P3511642755213886083.correct : A047203.P3511642755213886083.Spec := by
  intro n
  have hrec : ∀ k, A047203.P9378854928714187791.a k =
      (((5 * k + 3) / 4 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · interval_cases k
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 5]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
        simp only [A047203.P9378854928714187791.a]
        rw [h]
        norm_num
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 5]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
        simp only [A047203.P9378854928714187791.a]
        rw [h]
        norm_num
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 5]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
        simp only [A047203.P9378854928714187791.a]
        rw [h]
        norm_num
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 5]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
        simp only [A047203.P9378854928714187791.a]
        rw [h]
        norm_num
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 5]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
        simp only [A047203.P9378854928714187791.a]
        rw [h]
        norm_num
    · push_neg at hk
      have hstep : A047203.P9378854928714187791.a k =
          A047203.P9378854928714187791.a (k - 1) +
          A047203.P9378854928714187791.a (k - 4) -
          A047203.P9378854928714187791.a (k - 5) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 3, 4, 5]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k)
          (by simp; exact hk)
        simp only [A047203.P9378854928714187791.a]
        rw [h]
        simp [show k - 1 < k by omega, show k - 4 < k by omega,
          show k - 5 < k by omega]
      rw [hstep, ih (k - 1) (by omega), ih (k - 4) (by omega),
        ih (k - 5) (by omega)]
      have hshift : ∀ t : ℕ, (5 * (t + 4) + 3) / 4 = (5 * t + 3) / 4 + 5 := by
        intro t
        omega
      have hA : (5 * (k - 1) + 3) / 4 = (5 * (k - 5) + 3) / 4 + 5 := by
        have h := hshift (k - 5)
        have e : k - 5 + 4 = k - 1 := by omega
        rw [e] at h
        exact h
      have hB : (5 * k + 3) / 4 = (5 * (k - 4) + 3) / 4 + 5 := by
        have h := hshift (k - 4)
        have e : k - 4 + 4 = k := by omega
        rw [e] at h
        exact h
      have hnat : (5 * k + 3) / 4 + (5 * (k - 5) + 3) / 4 =
          (5 * (k - 1) + 3) / 4 + (5 * (k - 4) + 3) / 4 := by omega
      have hcast : (((5 * k + 3) / 4 : ℕ) : ℤ) +
          (((5 * (k - 5) + 3) / 4 : ℕ) : ℤ) =
          (((5 * (k - 1) + 3) / 4 : ℕ) : ℤ) +
          (((5 * (k - 4) + 3) / 4 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      linarith
  have hf1 : ∀ j, P3511642755213886083.f1 j =
      (1 - (j : ℚ)) / 5 + (j : ℚ) := by
    intro j
    simp only [P3511642755213886083.f1, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hp_succ : (n : ℚ) < P3511642755213886083.f1 ((5 * n + 3) / 4) := by
    rw [hf1]
    have hnat : 5 * n < 1 + 4 * ((5 * n + 3) / 4) := by omega
    have hcast : 5 * (n : ℚ) < 1 + 4 * (((5 * n + 3) / 4 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hp_min : ∀ j, j < (5 * n + 3) / 4 →
      ¬ ((n : ℚ) < P3511642755213886083.f1 j) := by
    intro j hj hjlt
    rw [hf1 j] at hjlt
    have hnat : 1 + 4 * j ≤ 5 * n := by omega
    have hcast : (1 : ℚ) + 4 * (j : ℚ) ≤ 5 * (n : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hcount_zero : ∀ t : ℕ,
      (∀ j, j < t → ¬ ((n : ℚ) < P3511642755213886083.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P3511642755213886083.f1 j) t = 0 := by
    intro t
    induction t with
    | zero =>
        intro _
        simp
    | succ t ih =>
        intro h
        have ht : ¬ ((n : ℚ) < P3511642755213886083.f1 t) := h t (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', ht]
  have hcount : Nat.count (fun j => (n : ℚ) < P3511642755213886083.f1 j)
      ((5 * n + 3) / 4) = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℚ) < P3511642755213886083.f1 j) 0 =
      (5 * n + 3) / 4 := by
    have h := Nat.nth_count
      (p := fun j => (n : ℚ) < P3511642755213886083.f1 j) hp_succ
    rw [hcount] at h
    exact h
  have hnth0 : SequenceMachineLib.nth
      (fun j => (n : ℚ) < P3511642755213886083.f1 j) 0 = (5 * n + 3) / 4 := by
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047203 (n + 1) = (((5 * n + 3) / 4 : ℕ) : ℤ) := by
    simp only [A047203]
    exact hrec n
  simp only [P3511642755213886083.a, SequenceMachineLib.memo_apply]
  rw [hnth0, hRHS]
