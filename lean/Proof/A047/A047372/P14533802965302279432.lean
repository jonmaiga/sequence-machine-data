import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047372.P14533802965302279432.correct : A047372.P14533802965302279432.Spec := by
  have hg0 : P14533802965302279432.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by simp)
    simpa [P14533802965302279432.f1] using h
  have hg1 : P14533802965302279432.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by simp)
    simpa [P14533802965302279432.f1] using h
  have hg2 : P14533802965302279432.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by simp)
    simpa [P14533802965302279432.f1] using h
  have hg3 : P14533802965302279432.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by simp)
    simpa [P14533802965302279432.f1] using h
  have hg4 : P14533802965302279432.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by simp)
    simpa [P14533802965302279432.f1] using h
  have hb0 : A047372.P3641374813680755785.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb1 : A047372.P3641374813680755785.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb2 : A047372.P3641374813680755785.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb3 : A047372.P3641374813680755785.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb4 : A047372.P3641374813680755785.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hf : ∀ n : ℕ, P14533802965302279432.f1 n = if n % 4 = 3 then 2 else if n % 4 = 0 ∧ n ≠ 0 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [hg0, hg1, hg2, hg3, hg4]
      · push_neg at hn
        have hrec : P14533802965302279432.f1 n = P14533802965302279432.f1 (n - 4) ^ P14533802965302279432.f1 (n - 2) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := n) (by simpa using hn)
          have h4 : n - 4 < n := by omega
          have h2 : n - 2 < n := by omega
          simpa [P14533802965302279432.f1, h4, h2] using h
        rw [hrec, IH (n - 4) (by omega), IH (n - 2) (by omega)]
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · have h2m : (n - 2) % 4 = 2 := by omega
          have h4m : (n - 4) % 4 = 0 := by omega
          simp [hr, h4m, h2m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 2 ≠ 0 by omega]
        · have h2m : (n - 2) % 4 = 3 := by omega
          have h4m : (n - 4) % 4 = 1 := by omega
          simp [hr, h4m, h2m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 2 ≠ 0 by omega]
        · have h2m : (n - 2) % 4 = 0 := by omega
          have h4m : (n - 4) % 4 = 2 := by omega
          simp [hr, h4m, h2m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 2 ≠ 0 by omega]
        · have h2m : (n - 2) % 4 = 1 := by omega
          have h4m : (n - 4) % 4 = 3 := by omega
          simp [hr, h4m, h2m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 2 ≠ 0 by omega]
  have hg_per : ∀ n : ℕ, 5 ≤ n → P14533802965302279432.f1 n = P14533802965302279432.f1 (n - 4) := by
    intro n hn
    rw [hf n, hf (n - 4)]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have h4m : (n - 4) % 4 = 0 := by omega
      simp [hr, h4m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega]
    · have h4m : (n - 4) % 4 = 1 := by omega
      simp [hr, h4m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega]
    · have h4m : (n - 4) % 4 = 2 := by omega
      simp [hr, h4m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega]
    · have h4m : (n - 4) % 4 = 3 := by omega
      simp [hr, h4m, show n ≠ 0 by omega, show n - 4 ≠ 0 by omega]
  have hb_rec : ∀ n : ℕ, 5 ≤ n → A047372.P3641374813680755785.a n = A047372.P3641374813680755785.a (n - 1) + A047372.P3641374813680755785.a (n - 4) - A047372.P3641374813680755785.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    simpa [A047372.P3641374813680755785.a, show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega] using h
  have ha_eq : ∀ k : ℕ, P14533802965302279432.a k = ∑ j ∈ Finset.range (k + 1), P14533802965302279432.f1 j := by
    intro k
    simp [P14533802965302279432.a]
  have ha_step : ∀ k : ℕ, P14533802965302279432.a (k + 1) = P14533802965302279432.a k + P14533802965302279432.f1 (k + 1) := by
    intro k
    rw [ha_eq (k + 1), ha_eq k, Finset.sum_range_succ]
  have hmain : ∀ n : ℕ, (P14533802965302279432.a n : ℤ) = A047372.P3641374813680755785.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [ha_eq, Finset.sum_range_succ, hg0, hg1, hg2, hg3, hg4, hb0, hb1, hb2, hb3, hb4]
      · push_neg at hn
        have IH1 := IH (n - 1) (by omega)
        have IH4 := IH (n - 4) (by omega)
        have IH5 := IH (n - 5) (by omega)
        have step_n : P14533802965302279432.a n = P14533802965302279432.a (n - 1) + P14533802965302279432.f1 n := by
          have h := ha_step (n - 1)
          rw [show n - 1 + 1 = n by omega] at h
          exact h
        have step_4 : P14533802965302279432.a (n - 4) = P14533802965302279432.a (n - 5) + P14533802965302279432.f1 (n - 4) := by
          have h := ha_step (n - 5)
          rw [show n - 5 + 1 = n - 4 by omega] at h
          exact h
        have hcast : (P14533802965302279432.a (n - 4) : ℤ) = (P14533802965302279432.a (n - 5) : ℤ) + (P14533802965302279432.f1 (n - 4) : ℤ) := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) step_4
          simpa using h
        have hdiff : (P14533802965302279432.f1 (n - 4) : ℤ) = A047372.P3641374813680755785.a (n - 4) - A047372.P3641374813680755785.a (n - 5) := by
          rw [IH4, IH5] at hcast
          omega
        rw [hb_rec n hn, step_n, hg_per n hn]
        push_cast
        rw [IH1, hdiff]
        ring
  intro n
  simpa [A047372] using hmain n
