import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-6)-a(n-7)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4, a(4)=5, a(5)=6, a(6)=7` -/
theorem A047318.P13689672760318496057.correct : A047318.P13689672760318496057.Spec := by
  have hfgen : ∀ a : ℤ, ⌊(a : ℚ) / 6⌋ = a / 6 := by
    intro a
    rw [Int.floor_eq_iff]
    have h1 : 6 * (a / 6) ≤ a := by omega
    have h2 : a < 6 * (a / 6 + 1) := by omega
    have h1Q : (6 : ℚ) * ((a / 6 : ℤ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast h1
    have h2Q : (a : ℚ) < 6 * (((a / 6 : ℤ) : ℚ) + 1) := by
      have h2' : (a : ℚ) < ((6 * (a / 6 + 1) : ℤ) : ℚ) := by exact_mod_cast h2
      push_cast at h2'
      linarith
    constructor
    · linarith
    · linarith
  have hf : ∀ n : ℕ, ⌊((n : ℤ) - 3 : ℚ) / 6⌋ = ((n : ℤ) - 3) / 6 := by
    intro n
    have e : ((n : ℤ) - 3 : ℚ) = (((n : ℤ) - 3 : ℤ) : ℚ) := by simp
    rw [e]
    exact hfgen _
  have hA : ∀ n : ℕ, A047318 (n + 1) = (n : ℤ) + 1 + ((n : ℤ) - 3) / 6 := by
    intro n
    simp only [A047318, A047318.P2905461629642307148.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hf]
  intro n
  rw [hA n]
  induction n using Nat.strong_induction_on with
  | h n IH =>
    by_cases hn : n < 7
    · interval_cases n <;> norm_num [P13689672760318496057.a, SequenceMachineLib.rec_of_lt]
    · push_neg at hn
      have hrec : P13689672760318496057.a n =
          P13689672760318496057.a (n - 1) + P13689672760318496057.a (n - 6) -
            P13689672760318496057.a (n - 7) := by
        have hle : ([0, 1, 2, 4, 5, 6, 7] : List ℤ).length ≤ n := by simpa using hn
        unfold P13689672760318496057.a
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        simp [show n - 1 < n by omega, show n - 6 < n by omega, show n - 7 < n by omega]
      have h1 := IH (n - 1) (by omega)
      have h6 := IH (n - 6) (by omega)
      have h7 := IH (n - 7) (by omega)
      rw [hrec, h1, h6, h7]
      omega
