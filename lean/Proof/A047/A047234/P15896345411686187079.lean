import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-∑[n]%3` -/
theorem A047234.P15896345411686187079.correct : A047234.P15896345411686187079.Spec := by
  unfold P15896345411686187079.Spec
  intro n
  have h2sum : ∀ m : ℕ, 2 * (∑ j ∈ Finset.range (m + 1), j) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      ring_nf at ih ⊢
      omega
  have hLgen : ∀ m : ℕ, P15896345411686187079.a m =
      (2 * (m : ℤ)) - (((∑ j ∈ Finset.range (m + 1), j) % 3 : ℕ) : ℤ) := by
    intro m
    simp [P15896345411686187079.a, P15896345411686187079.f1]
  have hRgen : ∀ m : ℕ, A047234 (m + 1) = A047234.P14533108991925136628.a m := by
    intro m
    simp [A047234]
  have hb0 : A047234.P14533108991925136628.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb1 : A047234.P14533108991925136628.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb2 : A047234.P14533108991925136628.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb3 : A047234.P14533108991925136628.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hLgen n, hRgen n]
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, Finset.sum_range_succ]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have hb : A047234.P14533108991925136628.a (k + 4) =
          A047234.P14533108991925136628.a (k + 3) + A047234.P14533108991925136628.a (k + 1) -
            A047234.P14533108991925136628.a k := by
        have hlen : (4 : ℕ) ≤ k + 4 := by omega
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 4, 6]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k + 4) hlen
        simp only [A047234.P14533108991925136628.a]
        rw [h]
        dsimp only
        rw [if_pos (show k + 4 - 1 < k + 4 by omega),
          if_pos (show k + 4 - 3 < k + 4 by omega),
          if_pos (show k + 4 - 4 < k + 4 by omega)]
        rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
          show k + 4 - 4 = k by omega]
      have ih3 : A047234.P14533108991925136628.a (k + 3) =
          (2 * ((k + 3 : ℕ) : ℤ)) - (((∑ j ∈ Finset.range (k + 3 + 1), j) % 3 : ℕ) : ℤ) := by
        have h := ih (k + 3) (by omega)
        rw [hLgen (k + 3), hRgen (k + 3)] at h
        exact h.symm
      have ih1 : A047234.P14533108991925136628.a (k + 1) =
          (2 * ((k + 1 : ℕ) : ℤ)) - (((∑ j ∈ Finset.range (k + 1 + 1), j) % 3 : ℕ) : ℤ) := by
        have h := ih (k + 1) (by omega)
        rw [hLgen (k + 1), hRgen (k + 1)] at h
        exact h.symm
      have ih0 : A047234.P14533108991925136628.a k =
          (2 * (k : ℤ)) - (((∑ j ∈ Finset.range (k + 1), j) % 3 : ℕ) : ℤ) := by
        have h := ih k (by omega)
        rw [hLgen k, hRgen k] at h
        exact h.symm
      rw [hb, ih3, ih1, ih0]
      have e0 := h2sum k
      have e1 := h2sum (k + 1)
      have e3 := h2sum (k + 3)
      have e4 := h2sum (k + 4)
      have hr_eq : (∑ j ∈ Finset.range (k + 4 + 1), j) % 3 +
            (∑ j ∈ Finset.range (k + 1), j) % 3 =
          (∑ j ∈ Finset.range (k + 3 + 1), j) % 3 +
            (∑ j ∈ Finset.range (k + 1 + 1), j) % 3 := by
        obtain ⟨q, r, hrlt, rfl⟩ : ∃ q r, r < 6 ∧ k = 6 * q + r :=
          ⟨k / 6, k % 6, Nat.mod_lt _ (by norm_num), by omega⟩
        interval_cases r <;> ring_nf at e0 e1 e3 e4 ⊢ <;> omega
      have hrZ : (((∑ j ∈ Finset.range (k + 4 + 1), j) % 3 : ℕ) : ℤ) +
            (((∑ j ∈ Finset.range (k + 1), j) % 3 : ℕ) : ℤ) =
          (((∑ j ∈ Finset.range (k + 3 + 1), j) % 3 : ℕ) : ℤ) +
            (((∑ j ∈ Finset.range (k + 1 + 1), j) % 3 : ℕ) : ℤ) := by
        exact_mod_cast hr_eq
      push_cast at hrZ ⊢
      omega
