import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5*(n+1)-a(n-1)-4` with `a(0)=2` -/
theorem A047211.P11831002531497893370.correct : A047211.P11831002531497893370.Spec := by
  have hfloor_even : ∀ m k : ℕ, m = 2 * k →
      ⌊(((5 * (m + 1) : ℤ) - 1 : ℚ) / 2)⌋ = 5 * (k : ℤ) + 2 := by
    intro m k hm
    subst hm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor_odd : ∀ m k : ℕ, m = 2 * k + 1 →
      ⌊(((5 * (m + 1) : ℤ) - 1 : ℚ) / 2)⌋ = 5 * (k : ℤ) + 4 := by
    intro m k hm
    subst hm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have key : ∀ n : ℕ, P11831002531497893370.a n =
      ⌊(((5 * (n + 1) : ℤ) - 1 : ℚ) / 2)⌋ := by
    intro n
    induction n with
    | zero =>
      have h0 : P11831002531497893370.a 0 = 2 := by
        have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2]
          (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 4) (n := 0) (by simp)
        simpa [P11831002531497893370.a] using h
      rw [h0]
      symm
      rw [Int.floor_eq_iff]
      norm_num
    | succ n ih =>
      have hstep : P11831002531497893370.a (n + 1) =
          5 * ((n : ℤ) + 1 + 1) - P11831002531497893370.a n - 4 := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [2]
          (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 4) (n := n + 1) (by simp)
        simpa [P11831002531497893370.a] using h
      rw [hstep, ih]
      obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · have hFn := hfloor_even n k hk
        have hFn1 := hfloor_odd (n + 1) k (by omega)
        rw [hFn, hFn1]
        omega
      · have hFn := hfloor_odd n k hk
        have hFn1 := hfloor_even (n + 1) (k + 1) (by omega)
        rw [hFn, hFn1]
        omega
  unfold P11831002531497893370.Spec
  intro n
  rw [key n]
  simp [A047211, P10684365419196022645.a]
