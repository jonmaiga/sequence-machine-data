import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-3))²]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=1` -/
theorem A047258.P14855944783157905955.correct : A047258.P14855944783157905955.Spec := by
  have hf0 : P14855944783157905955.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 1, 1] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 0) (by simp)
    simpa [P14855944783157905955.f1] using h
  have hf1 : P14855944783157905955.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 1, 1] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 1) (by simp)
    simpa [P14855944783157905955.f1] using h
  have hf2 : P14855944783157905955.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 1, 1] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 2) (by simp)
    simpa [P14855944783157905955.f1] using h
  have hf3 : P14855944783157905955.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 1, 1] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 3) (by simp)
    simpa [P14855944783157905955.f1] using h
  have hb0 : P9073791806533743364.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [P9073791806533743364.a] using h
  have hb1 : P9073791806533743364.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [P9073791806533743364.a] using h
  have hb2 : P9073791806533743364.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [P9073791806533743364.a] using h
  have hb3 : P9073791806533743364.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [P9073791806533743364.a] using h
  have hf_rec : ∀ n : ℕ, 4 ≤ n → P14855944783157905955.f1 n = (2 - P14855944783157905955.f1 (n - 3)) ^ 2 := by
    intro n hn
    have hlen : ([0, 4, 1, 1] : List ℤ).length ≤ n := by
      simp
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 4, 1, 1] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := n) hlen
    have hlt : n - 3 < n := by omega
    simpa [P14855944783157905955.f1, hlt] using h
  have hb_rec : ∀ n : ℕ, 4 ≤ n → P9073791806533743364.a n = P9073791806533743364.a (n - 1) + P9073791806533743364.a (n - 3) - P9073791806533743364.a (n - 4) := by
    intro n hn
    have hlen : ([0, 4, 5, 6] : List ℤ).length ≤ n := by
      simp
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P9073791806533743364.a, h1, h3, h4] using h
  have hf_pattern : ∀ n : ℕ, 1 ≤ n → (n % 3 = 1 ∧ P14855944783157905955.f1 n = 4) ∨ (n % 3 = 2 ∧ P14855944783157905955.f1 n = 1) ∨ (n % 3 = 0 ∧ P14855944783157905955.f1 n = 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn1
      by_cases hn4 : 4 ≤ n
      · obtain ⟨hmod, hfval⟩ | ⟨hmod, hfval⟩ | ⟨hmod, hfval⟩ := IH (n - 3) (by omega) (by omega)
        · left
          refine ⟨by omega, ?_⟩
          rw [hf_rec n hn4, hfval]
          norm_num
        · right
          left
          refine ⟨by omega, ?_⟩
          rw [hf_rec n hn4, hfval]
          norm_num
        · right
          right
          refine ⟨by omega, ?_⟩
          rw [hf_rec n hn4, hfval]
          norm_num
      · have hlt : n < 4 := by omega
        interval_cases n
        · simp [hf1]
        · simp [hf2]
        · simp [hf3]
  have hf_step : ∀ n : ℕ, 4 ≤ n → P14855944783157905955.f1 n = P14855944783157905955.f1 (n - 3) := by
    intro n hn
    rw [hf_rec n hn]
    obtain ⟨-, hfval⟩ | ⟨-, hfval⟩ | ⟨-, hfval⟩ := hf_pattern (n - 3) (by omega)
    · rw [hfval]
      norm_num
    · rw [hfval]
      norm_num
    · rw [hfval]
      norm_num
  have hs_b : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P14855944783157905955.f1 j) = P9073791806533743364.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn4 : 4 ≤ n
      · have hsum_n : (∑ j ∈ Finset.range (n + 1), P14855944783157905955.f1 j) = P9073791806533743364.a (n - 1) + P14855944783157905955.f1 (n - 3) := by
          have IH1 := IH (n - 1) (by omega)
          have e2 : (n - 1) + 1 = n := by omega
          rw [e2] at IH1
          rw [Finset.sum_range_succ, hf_step n hn4, IH1]
        have hdiff_eq : P9073791806533743364.a (n - 3) = P9073791806533743364.a (n - 4) + P14855944783157905955.f1 (n - 3) := by
          have IH3 := IH (n - 3) (by omega)
          have IH4 := IH (n - 4) (by omega)
          have hstep_sum : (∑ j ∈ Finset.range ((n - 3) + 1), P14855944783157905955.f1 j) = (∑ j ∈ Finset.range ((n - 4) + 1), P14855944783157905955.f1 j) + P14855944783157905955.f1 (n - 3) := by
            rw [Finset.sum_range_succ]
            have e : n - 3 = (n - 4) + 1 := by omega
            rw [e]
          rw [IH3, IH4] at hstep_sum
          exact hstep_sum
        have hbn := hb_rec n hn4
        omega
      · have hlt : n < 4 := by omega
        interval_cases n
        · simp [Finset.sum_range_succ, hf0, hb0]
        · simp [Finset.sum_range_succ, hf0, hf1, hb1]
        · simp [Finset.sum_range_succ, hf0, hf1, hf2, hb2]
        · simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb3]
  intro n
  have h := hs_b n
  simp only [P14855944783157905955.a, SequenceMachineLib.memo_apply, A047258]
  simpa using h
