import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[C(n, 2)])]-2` -/
theorem A047371.P11287632475938099418.correct : A047371.P11287632475938099418.Spec := by
  have hf2_def : ∀ j, P11287632475938099418.f2 j = Nat.choose j 2 :=
    fun j => rfl
  have hf1_def : ∀ j, P11287632475938099418.f1 j =
      Nat.gcd 2 (∑ k ∈ Finset.range (j + 1), P11287632475938099418.f2 k) :=
    fun j => rfl
  have ha_def : ∀ j, P11287632475938099418.a j =
      ((∑ k ∈ Finset.range (j + 1), P11287632475938099418.f1 k : ℕ) : ℤ) - 2 :=
    fun j => rfl
  have ha'_def : ∀ j, P266571998249854504.a j =
      SequenceMachineLib.rec [0, 2, 3, 5, 7]
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) j :=
    fun j => rfl
  have hf2succ : ∀ j, P11287632475938099418.f2 (j + 1) =
      P11287632475938099418.f2 j + j := by
    intro j
    rw [hf2_def, hf2_def]
    have h := Nat.choose_succ_succ j 1
    simp at h
    omega
  have hf1per : ∀ n, P11287632475938099418.f1 (n + 4) =
      P11287632475938099418.f1 n := by
    intro n
    have h1 : P11287632475938099418.f2 (n + 2) =
        P11287632475938099418.f2 (n + 1) + (n + 1) := hf2succ (n + 1)
    have h2 : P11287632475938099418.f2 (n + 3) =
        P11287632475938099418.f2 (n + 2) + (n + 2) := hf2succ (n + 2)
    have h3 : P11287632475938099418.f2 (n + 4) =
        P11287632475938099418.f2 (n + 3) + (n + 3) := hf2succ (n + 3)
    obtain ⟨t, ht⟩ : ∃ t, P11287632475938099418.f2 (n + 1) +
        P11287632475938099418.f2 (n + 2) + P11287632475938099418.f2 (n + 3) +
        P11287632475938099418.f2 (n + 4) = 2 * t := by
      refine ⟨2 * P11287632475938099418.f2 (n + 1) + 3 * (n + 1) + 2, ?_⟩
      omega
    have hS : (∑ j ∈ Finset.range (n + 4 + 1), P11287632475938099418.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P11287632475938099418.f2 j) + 2 * t := by
      simp only [Finset.sum_range_succ]
      omega
    have hmod : ((∑ j ∈ Finset.range (n + 1), P11287632475938099418.f2 j) +
        2 * t) % 2 =
        (∑ j ∈ Finset.range (n + 1), P11287632475938099418.f2 j) % 2 := by
      omega
    rw [hf1_def, hf1_def, hS,
      Nat.gcd_rec 2 ((∑ j ∈ Finset.range (n + 1), P11287632475938099418.f2 j) + 2 * t),
      Nat.gcd_rec 2 (∑ j ∈ Finset.range (n + 1), P11287632475938099418.f2 j), hmod]
  have hdiff : ∀ k, 1 ≤ k → P11287632475938099418.a k =
      P11287632475938099418.a (k - 1) + (P11287632475938099418.f1 k : ℤ) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel, ha_def, Finset.sum_range_succ]
      push_cast
      ring
  have key : ∀ n, P11287632475938099418.a n = P266571998249854504.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · have hc0 : P266571998249854504.a 0 = 0 := by
          rw [ha'_def]
          exact SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
        have hc1 : P266571998249854504.a 1 = 2 := by
          rw [ha'_def]
          exact SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
        have hc2 : P266571998249854504.a 2 = 3 := by
          rw [ha'_def]
          exact SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
        have hc3 : P266571998249854504.a 3 = 5 := by
          rw [ha'_def]
          exact SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
        have hc4 : P266571998249854504.a 4 = 7 := by
          rw [ha'_def]
          exact SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
        have hg46 : Nat.gcd 2 (Nat.choose 4 2) = 2 := by
          rw [show Nat.choose 4 2 = 6 from rfl, Nat.gcd_rec]
          simp
        interval_cases n <;> norm_num [ha_def, hf1_def, hf2_def, Finset.sum_range_succ,
          hc0, hc1, hc2, hc3, hc4, hg46]
      · have h5 : 5 ≤ n := by omega
        have hrec' : P266571998249854504.a n =
            P266571998249854504.a (n - 1) + P266571998249854504.a (n - 4) -
            P266571998249854504.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) h5
          simpa [ha'_def, show n - 1 < n by omega, show n - 4 < n by omega,
            show n - 5 < n by omega] using h
        rw [hrec', ← ih (n - 1) (by omega), ← ih (n - 4) (by omega),
          ← ih (n - 5) (by omega)]
        have hn1 := hdiff n (by omega)
        have hn4 := hdiff (n - 4) (by omega)
        have e : n - 4 - 1 = n - 5 := by omega
        rw [e] at hn4
        have hper : P11287632475938099418.f1 n =
            P11287632475938099418.f1 (n - 4) := by
          have h := hf1per (n - 4)
          rwa [show n - 4 + 4 = n by omega] at h
        have hcast : (P11287632475938099418.f1 n : ℤ) =
            (P11287632475938099418.f1 (n - 4) : ℤ) := by
          exact_mod_cast hper
        omega
  intro n
  exact key n
