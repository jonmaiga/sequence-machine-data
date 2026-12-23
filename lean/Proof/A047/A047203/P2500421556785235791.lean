import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-(n-1)%5]` -/
theorem A047203.P2500421556785235791.correct : A047203.P2500421556785235791.Spec := by
  classical
  intro n
  have hf : ∀ j, P2500421556785235791.f1 j = (j : ℤ) - Int.tmod ((j : ℤ) - 1) 5 := by
    intro j
    simp [P2500421556785235791.f1]
  have hiff : ∀ x : ℕ, (∀ j, P2500421556785235791.f1 j ≠ (x : ℤ)) ↔ x % 5 ≠ 1 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      obtain ⟨k, hk⟩ : ∃ k : ℕ, x = 5 * k + 1 := ⟨x / 5, by omega⟩
      have hkZ : (x : ℤ) = 5 * (k : ℤ) + 1 := by omega
      have ht : Int.tmod ((x : ℤ) - 1) 5 = 0 := by
        rw [hkZ]
        have he : (5 * (k : ℤ) + 1 - 1) = (k : ℤ) * 5 := by ring
        rw [he]
        simp
      rw [hf x, ht]
      simp
    · intro hx j hj
      rw [hf j] at hj
      have hx1 : x % 5 = 1 := by
        have hid := Int.mul_tdiv_add_tmod ((j : ℤ) - 1) 5
        omega
      exact hx hx1
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P2500421556785235791.f1 j ≠ (x : ℤ)) m = m - (m + 3) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 5 = 1
      · have hp : ¬ (∀ j, P2500421556785235791.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P2500421556785235791.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P2500421556785235791.f1 j ≠ (((n + (n + 3) / 4 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P2500421556785235791.f1 j ≠ (x : ℤ)) (n + (n + 3) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P2500421556785235791.f1 j ≠ (x : ℤ)) n = n + (n + 3) / 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P2500421556785235791.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P2500421556785235791.a n = n + (n + 3) / 4 := by
    simp only [P2500421556785235791.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have key : ∀ m : ℕ, P9378854928714187791.a m = (((m + (m + 3) / 4 : ℕ)) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 5
    · have hseed : P9378854928714187791.a m = ([0, 2, 3, 4, 5] : List ℤ)[m]'(by simpa using hm) := by
        simp only [P9378854928714187791.a]
        exact SequenceMachineLib.rec_of_lt _ _ (by simpa using hm)
      interval_cases m <;> simp [hseed]
    · have hm5 : 5 ≤ m := by omega
      have h1 : m - 1 < m := by omega
      have h4 : m - 4 < m := by omega
      have h5 : m - 5 < m := by omega
      have hrec : P9378854928714187791.a m = P9378854928714187791.a (m - 1) + P9378854928714187791.a (m - 4) - P9378854928714187791.a (m - 5) := by
        simp only [P9378854928714187791.a]
        rw [@SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m (by simpa using hm5)]
        simp [h1, h4, h5]
      rw [hrec, ih (m - 1) h1, ih (m - 4) h4, ih (m - 5) h5]
      omega
  have hRHS : A047203 (n + 1) = (((n + (n + 3) / 4 : ℕ)) : ℤ) := by
    show P9378854928714187791.a (n + 1 - 1) = (((n + (n + 3) / 4 : ℕ)) : ℤ)
    rw [show n + 1 - 1 = n from by omega]
    exact key n
  rw [ha, hRHS]
