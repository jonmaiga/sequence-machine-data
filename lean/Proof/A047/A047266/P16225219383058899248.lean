import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-3))²]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1` -/
theorem A047266.P16225219383058899248.correct : A047266.P16225219383058899248.Spec := by
  have hf0 : A047266.P16225219383058899248.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 1] (fun n (f1 : ℕ → ℤ) => (2 - f1 (n - 3)) ^ 2) (n := 0) (by decide)
    exact h
  have hf1 : A047266.P16225219383058899248.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 1] (fun n (f1 : ℕ → ℤ) => (2 - f1 (n - 3)) ^ 2) (n := 1) (by decide)
    exact h
  have hf2 : A047266.P16225219383058899248.f1 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 1] (fun n (f1 : ℕ → ℤ) => (2 - f1 (n - 3)) ^ 2) (n := 2) (by decide)
    exact h
  have hf3 : A047266.P16225219383058899248.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 1] (fun n (f1 : ℕ → ℤ) => (2 - f1 (n - 3)) ^ 2) (n := 3) (by decide)
    exact h
  have hb0 : A047266.P2940400626504877787.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 5, 6] (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hb1 : A047266.P2940400626504877787.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 5, 6] (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hb2 : A047266.P2940400626504877787.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 5, 6] (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hb3 : A047266.P2940400626504877787.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 5, 6] (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hf_rec : ∀ n, 4 ≤ n → A047266.P16225219383058899248.f1 n = (2 - A047266.P16225219383058899248.f1 (n - 3)) ^ 2 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 4, 1] (fun n (f1 : ℕ → ℤ) => (2 - f1 (n - 3)) ^ 2) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simp [hlt] at h
    exact h
  have hb_rec : ∀ n, 4 ≤ n → A047266.P2940400626504877787.a n = A047266.P2940400626504877787.a (n - 1) + A047266.P2940400626504877787.a (n - 3) - A047266.P2940400626504877787.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 5, 6] (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simp [h1, h3, h4] at h
    exact h
  have ha_eq : ∀ n, A047266.P16225219383058899248.a n = ∑ j ∈ Finset.range (n + 1), A047266.P16225219383058899248.f1 j := by
    intro n
    simp [A047266.P16225219383058899248.a]
  have ha_succ : ∀ n, A047266.P16225219383058899248.a (n + 1) = A047266.P16225219383058899248.a n + A047266.P16225219383058899248.f1 (n + 1) := by
    intro n
    rw [ha_eq (n + 1), ha_eq n, Finset.sum_range_succ]
  have key : ∀ n, A047266.P16225219383058899248.a n = A047266.P2940400626504877787.a n ∧ (1 ≤ n → A047266.P16225219383058899248.f1 n = 1 ∨ A047266.P16225219383058899248.f1 n = 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · have hn_eq : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hn_eq with rfl | rfl | rfl | rfl
        · constructor
          · norm_num [ha_eq, hf0, hb0, Finset.sum_range_succ]
          · intro h
            exfalso
            omega
        · constructor
          · norm_num [ha_eq, hf0, hf1, hb1, Finset.sum_range_succ]
          · intro _
            left
            exact hf1
        · constructor
          · norm_num [ha_eq, hf0, hf1, hf2, hb2, Finset.sum_range_succ]
          · intro _
            right
            exact hf2
        · constructor
          · norm_num [ha_eq, hf0, hf1, hf2, hf3, hb3, Finset.sum_range_succ]
          · intro _
            left
            exact hf3
      · have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih1a : A047266.P16225219383058899248.a (n - 1) = A047266.P2940400626504877787.a (n - 1) := ih1.1
        have ih3a : A047266.P16225219383058899248.a (n - 3) = A047266.P2940400626504877787.a (n - 3) := ih3.1
        have ih4a : A047266.P16225219383058899248.a (n - 4) = A047266.P2940400626504877787.a (n - 4) := ih4.1
        have hf3val : A047266.P16225219383058899248.f1 (n - 3) = 1 ∨ A047266.P16225219383058899248.f1 (n - 3) = 4 := ih3.2 (by omega)
        have hf_n_eq : A047266.P16225219383058899248.f1 n = A047266.P16225219383058899248.f1 (n - 3) := by
          rw [hf_rec n (by omega)]
          rcases hf3val with h | h <;> rw [h] <;> norm_num
        have hdiff : A047266.P16225219383058899248.f1 (n - 3) = A047266.P2940400626504877787.a (n - 3) - A047266.P2940400626504877787.a (n - 4) := by
          have hsucc := ha_succ (n - 4)
          have e : n - 4 + 1 = n - 3 := by omega
          rw [e] at hsucc
          omega
        have hsucc_n := ha_succ (n - 1)
        have e1 : n - 1 + 1 = n := by omega
        rw [e1] at hsucc_n
        have hb_n := hb_rec n (by omega)
        constructor
        · omega
        · intro _
          rw [hf_n_eq]
          exact hf3val
  intro n
  exact (key n).1
