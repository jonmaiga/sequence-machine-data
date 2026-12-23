import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n+A004524(n+1)` -/
theorem A047273.P17152455049461520476.correct : A047273.P17152455049461520476.Spec := by
  intro n
  have h04 : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have hpos : (0 : ℚ) < 4 := by norm_num
    constructor
    · rw [le_div_iff₀ hpos]
      have hnat : k / 4 * 4 ≤ k := by omega
      exact_mod_cast hnat
    · rw [div_lt_iff₀ hpos]
      have hnat : k < (k / 4 + 1) * 4 := by omega
      exact_mod_cast hnat
  have h1f : ∀ m : ℕ, ⌊((m : ℚ) + 1) / 4⌋ = (((m + 1) / 4 : ℕ) : ℤ) := by
    intro m
    have e : ((m : ℚ) + 1) = (((m + 1 : ℕ)) : ℚ) := by push_cast; ring
    rw [e]
    exact h04 _
  have hL : ∀ k : ℕ, P17152455049461520476.a k =
      (((k + (k + 1) / 4 + (k + 1 + 1) / 4 : ℕ)) : ℤ) := by
    intro k
    simp only [P17152455049461520476.a, A004524,
      A004524.P8943215836771390324.a, SequenceMachineLib.memo_apply]
    rw [h04 (k + 1), h1f (k + 1)]
    push_cast
    ring
  have hid : ∀ m : ℕ, 4 ≤ m →
      (((m + (m + 1) / 4 + (m + 1 + 1) / 4 : ℕ)) : ℤ) =
      2 * (((m - 1 + (m - 1 + 1) / 4 + (m - 1 + 1 + 1) / 4 : ℕ)) : ℤ) -
      2 * (((m - 2 + (m - 2 + 1) / 4 + (m - 2 + 1 + 1) / 4 : ℕ)) : ℤ) +
      2 * (((m - 3 + (m - 3 + 1) / 4 + (m - 3 + 1 + 1) / 4 : ℕ)) : ℤ) -
      (((m - 4 + (m - 4 + 1) / 4 + (m - 4 + 1 + 1) / 4 : ℕ)) : ℤ) := by
    intro m hm
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ m = 4 * q + r :=
      ⟨m / 4, m % 4, Nat.mod_lt m (by norm_num), by omega⟩
    interval_cases r <;> omega
  have hmain : ∀ N n : ℕ, n ≤ N →
      P17152455049461520476.a n =
        A047273.P5050912492785340480.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp [hL, A047273.P5050912492785340480.a,
        SequenceMachineLib.rec_of_lt]
    | succ N ihN =>
      intro n hn
      by_cases hlt : n < 4
      · interval_cases n <;>
          simp [hL, A047273.P5050912492785340480.a,
            SequenceMachineLib.rec_of_lt]
      · have hm : 4 ≤ n := by omega
        have hrec : A047273.P5050912492785340480.a n =
            2 * A047273.P5050912492785340480.a (n - 1) -
            2 * A047273.P5050912492785340480.a (n - 2) +
            2 * A047273.P5050912492785340480.a (n - 3) -
            A047273.P5050912492785340480.a (n - 4) := by
          have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ n := by
            show 4 ≤ n
            omega
          simp only [A047273.P5050912492785340480.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show n - 1 < n by omega, show n - 2 < n by omega,
            show n - 3 < n by omega, show n - 4 < n by omega]
        rw [hL n, hrec, ← ihN (n - 1) (by omega), ← ihN (n - 2) (by omega),
          ← ihN (n - 3) (by omega), ← ihN (n - 4) (by omega),
          hL (n - 1), hL (n - 2), hL (n - 3), hL (n - 4)]
        exact hid n hm
  have h := hmain n n (le_refl n)
  simp only [A047273, Nat.add_sub_cancel]
  exact h
