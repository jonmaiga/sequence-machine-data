import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-Δ[a(n-3)-n]` with `a(0)=1, a(1)=1, a(2)=0` -/
theorem A047281.P208313911771212132.correct : A047281.P208313911771212132.Spec := by
  intro n
  have hf0 : P208313911771212132.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 0] : List ℤ) (fun n f1 => f1 (n - 3) - (n : ℤ)) (n := 0) (by decide)
    simpa [P208313911771212132.f1] using h
  have hf1 : P208313911771212132.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 0] : List ℤ) (fun n f1 => f1 (n - 3) - (n : ℤ)) (n := 1) (by decide)
    simpa [P208313911771212132.f1] using h
  have hf2 : P208313911771212132.f1 2 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 0] : List ℤ) (fun n f1 => f1 (n - 3) - (n : ℤ)) (n := 2) (by decide)
    simpa [P208313911771212132.f1] using h
  have hf_rec : ∀ n : ℕ, 3 ≤ n → P208313911771212132.f1 n = P208313911771212132.f1 (n - 3) - (n : ℤ) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 1, 0] : List ℤ) (fun n f1 => f1 (n - 3) - (n : ℤ)) (n := n) (by omega)
    have hlt : n - 3 < n := by omega
    simpa [P208313911771212132.f1, hlt] using h
  have hf3 : P208313911771212132.f1 3 = -2 := by
    have h3 := hf_rec 3 (by norm_num)
    norm_num [hf0] at h3
    exact h3
  have hfloor : ∀ m : ℕ, ⌊(((m + 3 : ℕ) : ℚ)) / 3⌋ = ⌊(m : ℚ) / 3⌋ + 1 := by
    intro m
    have heq : (((m + 3 : ℕ) : ℚ)) / 3 = (m : ℚ) / 3 + 1 := by
      push_cast
      ring
    rw [heq, Int.floor_add_one]
  have hdiff : ∀ n : ℕ, P208313911771212132.f1 (n + 1) - P208313911771212132.f1 n = -(n : ℤ) + 2 * ⌊(n : ℚ) / 3⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 3
      · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> norm_num [hf0, hf1, hf2, hf3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih := IH m (by omega)
        have h1 := hf_rec (m + 3 + 1) (by omega)
        have h2 := hf_rec (m + 3) (by omega)
        rw [show m + 3 + 1 - 3 = m + 1 by omega] at h1
        rw [show m + 3 - 3 = m by omega] at h2
        have hc3 : ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 3 := by omega
        have hc4 : ((m + 3 + 1 : ℕ) : ℤ) = (m : ℤ) + 4 := by omega
        rw [hc4] at h1
        rw [hc3] at h2
        rw [h1, h2, hfloor m, hc3]
        linarith [ih]
  have hd := hdiff n
  show (2 * (n : ℤ)) - (P208313911771212132.f1 (n + 1) - P208313911771212132.f1 n) = 3 * (n : ℤ) - 2 * ⌊(n : ℚ) / 3⌋
  linarith [hd]
