import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(n-floor(a(n-1)/2-n)/2)` with `a(0)=0` -/
theorem A047252.P6629751961795206355.correct : A047252.P6629751961795206355.Spec := by
  have floor_half : ∀ z : ℤ, ⌊(z : ℚ) / 2⌋ = z / 2 := by
    intro z
    rw [Int.floor_eq_iff]
    have h1 : 2 * (z / 2) ≤ z := by omega
    have h2 : z ≤ 2 * (z / 2) + 1 := by omega
    constructor
    · have h1q : ((2 * (z / 2) : ℤ) : ℚ) ≤ (z : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      linarith
    · have h2q : (z : ℚ) ≤ ((2 * (z / 2) + 1 : ℤ) : ℚ) := by exact_mod_cast h2
      push_cast at h2q
      linarith
  have hb_formula : ∀ m : ℕ, A047252.P1494296195459283499.a m =
      (m : ℤ) + (((m + 3) / 5 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 6
      · interval_cases m <;>
          simp [A047252.P1494296195459283499.a, SequenceMachineLib.rec_of_lt]
      · have hbrec : A047252.P1494296195459283499.a m =
            A047252.P1494296195459283499.a (m - 1) +
            A047252.P1494296195459283499.a (m - 5) -
            A047252.P1494296195459283499.a (m - 6) := by
          simp only [A047252.P1494296195459283499.a]
          rw [SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5, 6] : List ℤ) _ (by omega : 6 ≤ m)]
          simp [show m - 1 < m by omega, show m - 5 < m by omega, show m - 6 < m by omega]
        rw [hbrec, ih (m - 1) (by omega), ih (m - 5) (by omega), ih (m - 6) (by omega)]
        omega
  have hmain : ∀ n : ℕ, P6629751961795206355.a n =
      A047252.P1494296195459283499.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 1
      · interval_cases n
        simp [P6629751961795206355.a, A047252.P1494296195459283499.a,
          SequenceMachineLib.rec_of_lt]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have ihprev := ih m (by omega)
        have hrec : P6629751961795206355.a (m + 1) =
            ⌊((m + 1 : ℕ) : ℚ) -
              (⌊(P6629751961795206355.a m : ℚ) / 2 - ((m + 1 : ℕ) : ℚ)⌋ : ℚ) / 2⌋ := by
          simp only [P6629751961795206355.a]
          rw [SequenceMachineLib.rec_of_le ([0] : List ℤ) _ (by omega : 1 ≤ m + 1)]
          simp
        rw [hrec, ihprev]
        have hinner_arg : (A047252.P1494296195459283499.a m : ℚ) / 2 -
            ((m + 1 : ℕ) : ℚ) =
            ((A047252.P1494296195459283499.a m - 2 * ((m : ℤ) + 1) : ℤ) : ℚ) / 2 := by
          push_cast
          ring
        rw [hinner_arg, floor_half]
        have houter_arg : ((m + 1 : ℕ) : ℚ) -
            (((A047252.P1494296195459283499.a m - 2 * ((m : ℤ) + 1)) / 2 : ℤ) : ℚ) / 2 =
            ((2 * ((m : ℤ) + 1) -
              (A047252.P1494296195459283499.a m - 2 * ((m : ℤ) + 1)) / 2 : ℤ) : ℚ) / 2 := by
          push_cast
          ring
        rw [houter_arg, floor_half, hb_formula m, hb_formula (m + 1)]
        omega
  intro n
  rw [hmain n]
  simp [A047252]
