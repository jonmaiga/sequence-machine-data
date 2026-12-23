import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n+1)/3+n/2]` -/
theorem A047252.P11980180802647044693.correct : A047252.P11980180802647044693.Spec := by
  intro n
  have hstep : ∀ k, 6 ≤ k →
      P1494296195459283499.a k =
        P1494296195459283499.a (k - 1) + P1494296195459283499.a (k - 5) -
          P1494296195459283499.a (k - 6) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := k) (by simpa using hk)
    simpa [P1494296195459283499.a, show k - 1 < k by omega, show k - 5 < k by omega,
      show k - 6 < k by omega] using h
  have hB0 : P1494296195459283499.a 0 = 0 := by
    simpa [P1494296195459283499.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by simp)
  have hB1 : P1494296195459283499.a 1 = 1 := by
    simpa [P1494296195459283499.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by simp)
  have hB2 : P1494296195459283499.a 2 = 3 := by
    simpa [P1494296195459283499.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by simp)
  have hB3 : P1494296195459283499.a 3 = 4 := by
    simpa [P1494296195459283499.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by simp)
  have hB4 : P1494296195459283499.a 4 = 5 := by
    simpa [P1494296195459283499.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by simp)
  have hB5 : P1494296195459283499.a 5 = 6 := by
    simpa [P1494296195459283499.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by simp)
  have hB : ∀ m, (((6 * m + 3) / 5 : ℕ) : ℤ) = P1494296195459283499.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 6
    · interval_cases m <;> norm_num [hB0, hB1, hB2, hB3, hB4, hB5]
    · have hm6 : 6 ≤ m := by omega
      rw [hstep m hm6, ← ih (m - 1) (by omega), ← ih (m - 5) (by omega),
        ← ih (m - 6) (by omega)]
      have h1 : (6 * m + 3) / 5 = (6 * (m - 5) + 3) / 5 + 6 := by
        have he : 6 * m + 3 = (6 * (m - 5) + 3) + 30 := by omega
        rw [he]
        omega
      have h2 : (6 * (m - 1) + 3) / 5 = (6 * (m - 6) + 3) / 5 + 6 := by
        have he : 6 * (m - 1) + 3 = (6 * (m - 6) + 3) + 30 := by omega
        rw [he]
        omega
      have h1z : (((6 * m + 3) / 5 : ℕ) : ℤ) =
          (((6 * (m - 5) + 3) / 5 : ℕ) : ℤ) + 6 := by
        rw [h1]
        push_cast
        ring
      have h2z : (((6 * (m - 1) + 3) / 5 : ℕ) : ℤ) =
          (((6 * (m - 6) + 3) / 5 : ℕ) : ℤ) + 6 := by
        rw [h2]
        push_cast
        ring
      linarith
  have hnat : ∀ j, ((n : ℚ) < P11980180802647044693.f1 j) ↔ 6 * n < 5 * j + 2 := by
    intro j
    simp only [P11980180802647044693.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h' : ((6 * n : ℕ) : ℚ) < ((5 * j + 2 : ℕ) : ℚ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h'
    · intro h
      have h' : ((6 * n : ℕ) : ℚ) < ((5 * j + 2 : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h'
      push_cast
      linarith
  have hpm : ((n : ℚ) < P11980180802647044693.f1 ((6 * n + 3) / 5)) :=
    (hnat _).mpr (by omega)
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((n : ℚ) < P11980180802647044693.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P11980180802647044693.f1 j) m = 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro h
        have hm : ¬ ((n : ℚ) < P11980180802647044693.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℚ) < P11980180802647044693.f1 j)
      ((6 * n + 3) / 5) = 0 := by
    apply hcount_zero
    intro j hj
    rw [hnat j]
    omega
  have hnth : Nat.nth (fun j => (n : ℚ) < P11980180802647044693.f1 j) 0 =
      (6 * n + 3) / 5 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P11980180802647044693.f1 j) hpm
    rw [hcount] at h
    exact h
  have ha : P11980180802647044693.a n = (6 * n + 3) / 5 := by
    simp only [P11980180802647044693.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  simp only [A047252, Nat.add_sub_cancel]
  exact hB n
