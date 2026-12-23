import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*(n+1)+ceil((n+1)/2)-1` -/
theorem A047280.P16902225848466973586.correct : A047280.P16902225848466973586.Spec := by
  intro n
  have hceil : ∀ k : ℕ, ⌈(k : ℚ) / 2⌉ + ⌈((k + 1 : ℕ) : ℚ) / 2⌉ = (k : ℤ) + 1 := by
    intro k
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h1 : ⌈(k : ℚ) / 2⌉ = (r : ℤ) := by
        rw [Int.ceil_eq_iff, hr]
        constructor <;> push_cast <;> linarith
      have h2 : ⌈((k + 1 : ℕ) : ℚ) / 2⌉ = (r : ℤ) + 1 := by
        rw [Int.ceil_eq_iff, hr]
        constructor <;> push_cast <;> linarith
      rw [h1, h2, hr]
      push_cast
      ring
    · have h1 : ⌈(k : ℚ) / 2⌉ = (r : ℤ) + 1 := by
        rw [Int.ceil_eq_iff, hr]
        constructor <;> push_cast <;> linarith
      have h2 : ⌈((k + 1 : ℕ) : ℚ) / 2⌉ = (r : ℤ) + 1 := by
        rw [Int.ceil_eq_iff, hr]
        constructor <;> push_cast <;> linarith
      rw [h1, h2, hr]
      push_cast
      ring
  have key : ∀ m : ℕ, A047280.P12146941231578351570.a m =
      3 * ((m : ℤ) + 1) + ⌈((m : ℚ) + 1) / 2⌉ - 1 := by
    intro m
    induction m with
    | zero =>
      have h0 : A047280.P12146941231578351570.a 0 = 3 := by
        have h := SequenceMachineLib.rec_of_lt ([3] : List ℤ)
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by norm_num)
        simpa [A047280.P12146941231578351570.a] using h
      rw [h0]
      have hc : ⌈(((0 : ℕ) : ℚ) + 1) / 2⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> norm_num
      rw [hc]
      norm_num
    | succ m ih =>
      have hlen : ([3] : List ℤ).length ≤ m + 1 := Nat.le_add_left 1 m
      have hrec : A047280.P12146941231578351570.a (m + 1) =
          7 * (((m : ℤ) + 1) + 1) - A047280.P12146941231578351570.a m - 5 := by
        have h := SequenceMachineLib.rec_of_le ([3] : List ℤ)
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := m + 1) hlen
        simpa [A047280.P12146941231578351570.a] using h
      rw [hrec, ih]
      have hc := hceil (m + 1)
      push_cast at hc
      push_cast
      linarith
  show (3 * ((n : ℤ) + 1) + ⌈((n : ℚ) + 1) / 2⌉ - 1) =
    A047280.P12146941231578351570.a n
  exact (key n).symm
