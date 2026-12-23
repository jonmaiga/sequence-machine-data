import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2*and(1, n)-3*n)` -/
theorem A047225.P1571435537790138423.correct : A047225.P1571435537790138423.Spec := by
  intro n
  have hlen : ([0, 1] : List ℕ).length = 2 := rfl
  have hb0 : A047225.P18263311134364995427.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (show 0 < ([0, 1] : List ℕ).length by rw [hlen]; omega)
    simpa [A047225.P18263311134364995427.a] using h
  have hb1 : A047225.P18263311134364995427.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (show 1 < ([0, 1] : List ℕ).length by rw [hlen]; omega)
    simpa [A047225.P18263311134364995427.a] using h
  have hmain : ∀ m, A047225.P18263311134364995427.a (m + 2) = A047225.P18263311134364995427.a m + 6 := by
    intro m
    have h := SequenceMachineLib.rec_of_le [0, 1] (fun n a => a (n - 2) + 6) (show ([0, 1] : List ℕ).length ≤ m + 2 by rw [hlen]; omega)
    have hlt : m < m + 2 := by omega
    have heq : m + 2 - 2 = m := by omega
    simpa [A047225.P18263311134364995427.a, hlt, heq] using h
  have hformula : ∀ k, A047225.P18263311134364995427.a (2 * k) = 6 * k ∧ A047225.P18263311134364995427.a (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · simpa using hb1
    | succ k ih =>
      constructor
      · show A047225.P18263311134364995427.a (2 * (k + 1)) = 6 * (k + 1)
        have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, hmain (2 * k), ih.1]
        ring
      · show A047225.P18263311134364995427.a (2 * (k + 1) + 1) = 6 * (k + 1) + 1
        have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [e, hmain (2 * k + 1), ih.2]
        ring
  have hland : ∀ m, Nat.land 1 m = m % 2 := by
    intro m
    simp
  have hL : ∀ m, P1571435537790138423.a m = |(2 * Nat.land 1 m : ℤ) - (3 * m : ℤ)| := by
    intro m
    simp only [P1571435537790138423.a, SequenceMachineLib.memo_apply]
  have hR : ∀ m, A047225 (m + 1) = (A047225.P18263311134364995427.a m : ℤ) := by
    intro m
    simp [A047225]
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [hL, hR]
    have hl : Nat.land 1 (2 * k) = 0 := by
      rw [hland]
      omega
    rw [hl, (hformula k).1]
    push_cast
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    rw [abs_of_nonpos (by linarith)]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [hL, hR]
    have hl : Nat.land 1 (2 * k + 1) = 1 := by
      rw [hland]
      omega
    rw [hl, (hformula k).2]
    push_cast
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    rw [abs_of_nonpos (by linarith)]
    omega
