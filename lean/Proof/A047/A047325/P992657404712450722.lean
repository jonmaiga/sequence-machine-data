import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²-round(n²/8)]` -/
theorem A047325.P992657404712450722.correct : A047325.P992657404712450722.Spec := by
  intro n
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway ((m ^ 2 : ℚ) / 8) =
      (((m ^ 2 + 4) / 8 : ℕ) : ℤ) := by
    intro m
    have h1 : ((m ^ 2 + 4) / 8 : ℕ) * 8 ≤ m ^ 2 + 4 := by omega
    have h2 : m ^ 2 + 4 < (((m ^ 2 + 4) / 8 : ℕ) + 1) * 8 := by omega
    have h1q : (((m ^ 2 + 4) / 8 : ℕ) : ℚ) ≤ (m : ℚ) ^ 2 / 8 + 1 / 2 := by
      have h : (((m ^ 2 + 4) / 8 : ℕ) : ℚ) * 8 ≤ (m : ℚ) ^ 2 + 4 := by
        exact_mod_cast h1
      linarith
    have h2q : (m : ℚ) ^ 2 / 8 + 1 / 2 < (((m ^ 2 + 4) / 8 : ℕ) : ℚ) + 1 := by
      have h : (m : ℚ) ^ 2 + 4 < ((((m ^ 2 + 4) / 8 : ℕ) : ℚ) + 1) * 8 := by
        exact_mod_cast h2
      linarith
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    exact ⟨h1q, h2q⟩
  have hf : ∀ m : ℕ, P992657404712450722.f1 m =
      (m ^ 2 : ℤ) - (((m ^ 2 + 4) / 8 : ℕ) : ℤ) := by
    intro m
    simp only [P992657404712450722.f1, SequenceMachineLib.memo_apply]
    rw [hround m]
  have hshift : ∀ m : ℕ, P992657404712450722.f1 (m + 4) =
      P992657404712450722.f1 m + 7 * (m : ℤ) + 14 := by
    intro m
    have hdiv : ((m + 4) ^ 2 + 4) / 8 = (m ^ 2 + 4) / 8 + (m + 2) := by
      have hexp : (m + 4) ^ 2 + 4 = (m ^ 2 + 4) + 8 * (m + 2) := by ring
      rw [hexp]
      omega
    rw [hf (m + 4), hf m, hdiv]
    push_cast
    ring
  have hArec : ∀ n : ℕ, 5 ≤ n → P992657404712450722.a n =
      P992657404712450722.a (n - 1) + P992657404712450722.a (n - 4) -
        P992657404712450722.a (n - 5) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [P992657404712450722.a, SequenceMachineLib.memo_apply]
    simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 4 = k + 1 by omega,
      show k + 5 - 5 = k by omega, show k + 5 + 1 = k + 6 by omega,
      show k + 4 + 1 = k + 5 by omega, show k + 1 + 1 = k + 2 by omega]
    simp only [show k + 6 = (k + 2) + 4 by omega, show k + 5 = (k + 1) + 4 by omega]
    rw [hshift (k + 2), hshift (k + 1), hshift k]
    push_cast
    ring
  have hBrec : ∀ n : ℕ, 5 ≤ n →
      A047325.P15002469086086084953.a n =
        A047325.P15002469086086084953.a (n - 1) +
          A047325.P15002469086086084953.a (n - 4) -
            A047325.P15002469086086084953.a (n - 5) := by
    intro n hn
    have hle : ([1, 2, 5, 6, 8] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [A047325.P15002469086086084953.a, h1, h4, h5] using h
  have hf0 : P992657404712450722.f1 0 = 0 := by rw [hf 0]; norm_num
  have hf1 : P992657404712450722.f1 1 = 1 := by rw [hf 1]; norm_num
  have hf2 : P992657404712450722.f1 2 = 3 := by rw [hf 2]; norm_num
  have hf3 : P992657404712450722.f1 3 = 8 := by rw [hf 3]; norm_num
  have hf4 : P992657404712450722.f1 4 = 14 := by rw [hf 4]; norm_num
  have hf5 : P992657404712450722.f1 5 = 22 := by rw [hf 5]; norm_num
  have ha0 : P992657404712450722.a 0 = 1 := by
    simp [P992657404712450722.a, SequenceMachineLib.memo_apply, hf0, hf1]
  have ha1 : P992657404712450722.a 1 = 2 := by
    simp [P992657404712450722.a, SequenceMachineLib.memo_apply, hf1, hf2]
  have ha2 : P992657404712450722.a 2 = 5 := by
    simp [P992657404712450722.a, SequenceMachineLib.memo_apply, hf2, hf3]
  have ha3 : P992657404712450722.a 3 = 6 := by
    simp [P992657404712450722.a, SequenceMachineLib.memo_apply, hf3, hf4]
  have ha4 : P992657404712450722.a 4 = 8 := by
    simp [P992657404712450722.a, SequenceMachineLib.memo_apply, hf4, hf5]
  have hb0 : A047325.P15002469086086084953.a 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by norm_num)
    simpa [A047325.P15002469086086084953.a] using h
  have hb1 : A047325.P15002469086086084953.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by norm_num)
    simpa [A047325.P15002469086086084953.a] using h
  have hb2 : A047325.P15002469086086084953.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by norm_num)
    simpa [A047325.P15002469086086084953.a] using h
  have hb3 : A047325.P15002469086086084953.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by norm_num)
    simpa [A047325.P15002469086086084953.a] using h
  have hb4 : A047325.P15002469086086084953.a 4 = 8 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 2, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by norm_num)
    simpa [A047325.P15002469086086084953.a] using h
  have hmain : ∀ n : ℕ, A047325.P15002469086086084953.a n =
      P992657404712450722.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          simp [hb0, hb1, hb2, hb3, hb4, ha0, ha1, ha2, ha3, ha4]
      · have hn5 : 5 ≤ n := by omega
        rw [hBrec n hn5, hArec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega),
          ih (n - 5) (by omega)]
  have h := hmain n
  simpa [A047325] using h.symm
