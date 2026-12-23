import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[Δ[n²]%3]+n` -/
theorem A047268.P1850722144537507116.correct : A047268.P1850722144537507116.Spec := by
  have hf_eq : ∀ k, P1850722144537507116.f1 k = Int.tmod (2 * (k : ℤ) + 1) 3 := by
    intro k
    simp only [P1850722144537507116.f1, P1850722144537507116.f2, SequenceMachineLib.memo_apply]
    congr 1
    push_cast
    ring
  have hf_per : ∀ k, P1850722144537507116.f1 (k + 3) = P1850722144537507116.f1 k := by
    intro k
    rw [hf_eq (k + 3), hf_eq k]
    have hcast : ∀ m : ℕ, (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) := by
      intro m
      push_cast
      ring
    rw [hcast (k + 3), hcast k]
    show (((2 * (k + 3) + 1) % 3 : ℕ) : ℤ) = (((2 * k + 1) % 3 : ℕ) : ℤ)
    congr 1
    omega
  have ha_succ : ∀ k, P1850722144537507116.a (k + 1) =
      P1850722144537507116.a k + P1850722144537507116.f1 (k + 1) + 1 := by
    intro k
    show (∑ j ∈ Finset.range (k + 1 + 1), P1850722144537507116.f1 j) + ((k + 1 : ℕ) : ℤ) =
      (∑ j ∈ Finset.range (k + 1), P1850722144537507116.f1 j) + (k : ℤ) +
        P1850722144537507116.f1 (k + 1) + 1
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hf0 : P1850722144537507116.f1 0 = 1 := by
    rw [hf_eq 0]
    decide
  have hf1 : P1850722144537507116.f1 1 = 0 := by
    rw [hf_eq 1]
    decide
  have hf2 : P1850722144537507116.f1 2 = 2 := by
    rw [hf_eq 2]
    decide
  have hf3 : P1850722144537507116.f1 3 = 1 := by
    rw [hf_eq 3]
    decide
  have ha0 : P1850722144537507116.a 0 = 1 := by
    simp only [P1850722144537507116.a, SequenceMachineLib.memo_apply]
    simp [hf0]
  have ha1 : P1850722144537507116.a 1 = 2 := by
    simpa [ha0, hf1] using ha_succ 0
  have ha2 : P1850722144537507116.a 2 = 5 := by
    simpa [ha1, hf2] using ha_succ 1
  have ha3 : P1850722144537507116.a 3 = 7 := by
    simpa [ha2, hf3] using ha_succ 2
  have hb0 : A047268.P1846918975062122750.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb1 : A047268.P1846918975062122750.a 1 = 2 := by
    show SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb2 : A047268.P1846918975062122750.a 2 = 5 := by
    show SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb3 : A047268.P1846918975062122750.a 3 = 7 := by
    show SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 7
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> rfl
  have hb_rec : ∀ k, A047268.P1846918975062122750.a (k + 4) =
      A047268.P1846918975062122750.a (k + 3) +
      A047268.P1846918975062122750.a (k + 1) -
      A047268.P1846918975062122750.a k := by
    intro k
    have hlen : ([1, 2, 5, 7] : List ℤ).length ≤ k + 4 := by
      show (4 : ℕ) ≤ k + 4
      omega
    show SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 4) =
      SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 3) +
      SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 1) -
      SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega, show k + 3 < k + 4 by omega,
      show k + 1 < k + 4 by omega, show k < k + 4 by omega,
      show k + 4 - 1 < k + 4 by omega, show k + 4 - 3 < k + 4 by omega,
      show k + 4 - 4 < k + 4 by omega]
  have ha_rec : ∀ k, P1850722144537507116.a (k + 4) =
      P1850722144537507116.a (k + 3) + P1850722144537507116.a (k + 1) -
      P1850722144537507116.a k := by
    intro k
    have h1 := ha_succ (k + 3)
    have h2 := ha_succ k
    have hp := hf_per (k + 1)
    simp only [show k + 3 + 1 = k + 4 by omega, show k + 1 + 3 = k + 4 by omega] at h1 hp
    linarith
  have hA : ∀ m, A047268 m =
      A047268.P1846918975062122750.a (m - 1) := fun m => rfl
  have hA' : ∀ m, A047268 (m + 1) =
      A047268.P1846918975062122750.a m := fun m => by simp [hA]
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  by_cases hn : n < 4
  · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hA, hA']
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [hA' (k + 4), hb_rec k, ha_rec k, ih (k + 3) (by omega), ih (k + 1) (by omega),
      ih k (by omega), hA' (k + 3), hA' (k + 1), hA' k]
