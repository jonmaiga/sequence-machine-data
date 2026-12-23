import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-ceil(xor(1, n-1)/4)` -/
theorem A047377.P13837706472279002076.correct : A047377.P13837706472279002076.Spec := by
  intro n
  have hxor_even : ∀ q : ℕ, (2 * q) ^^^ 1 = 2 * q + 1 := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor]
      simp
    | succ i =>
      rw [Nat.testBit_xor]
      have hd1 : (2 * q) / 2 = q := by omega
      have hd2 : (2 * q + 1) / 2 = q := by omega
      simp [Nat.testBit_succ, hd1, hd2]
  have hxor_odd : ∀ q : ℕ, (2 * q + 1) ^^^ 1 = 2 * q := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor]
      simp
    | succ i =>
      rw [Nat.testBit_xor]
      have hd1 : (2 * q + 1) / 2 = q := by omega
      have hd2 : (2 * q) / 2 = q := by omega
      simp [Nat.testBit_succ, hd1, hd2]
  by_cases hn0 : n = 0
  · subst hn0
    have hx0 : Int.xor (1 : ℤ) (-1) = -2 := by rfl
    simp only [P13837706472279002076.a, SequenceMachineLib.memo_apply,
      A047377, A047377.P13747638712742402340.a,
      SequenceMachineLib.memo_apply]
    norm_num [hx0]
  · have hn1 : 1 ≤ n := by omega
    have hsub : n + 1 - 1 = n := by omega
    simp only [P13837706472279002076.a, SequenceMachineLib.memo_apply,
      A047377, A047377.P13747638712742402340.a,
      SequenceMachineLib.memo_apply, hsub]
    obtain ⟨k, r, hr, hnr⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r + 1 := by
      refine ⟨(n - 1) / 4, (n - 1) % 4, Nat.mod_lt _ (by norm_num), ?_⟩
      have h := Nat.mod_add_div (n - 1) 4
      omega
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hrc with rfl | rfl | rfl | rfl
    · rw [hnr]
      simp only [add_zero]
      have hnat : (1 : ℕ) ^^^ (4 * k) = 4 * k + 1 := by
        rw [Nat.xor_comm]
        have h := hxor_even (2 * k)
        have e1 : 4 * k = 2 * (2 * k) := by ring
        rw [e1]
        exact h
      have hx : Int.xor (1 : ℤ) (((4 * k + 1 : ℕ) : ℤ) - 1) = 4 * (k : ℤ) + 1 := by
        have hcast : (((4 * k + 1 : ℕ) : ℤ) - 1) = ((4 * k : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        have hint : Int.xor (1 : ℤ) ((4 * k : ℕ) : ℤ)
            = (((1 : ℕ) ^^^ (4 * k) : ℕ) : ℤ) := rfl
        rw [hint, hnat]
        push_cast
        ring
      rw [hx]
      push_cast
      have hf2 : ⌊(4 * (k : ℚ) + 1) / 2⌋ = 2 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hf4 : ⌊(4 * (k : ℚ) + 1 - 2) / 4⌋ = (k : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hc : ⌈(4 * (k : ℚ) + 1) / 4⌉ = (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hf2, hf4, hc]
      omega
    · rw [hnr]
      have hnorm : 4 * k + 1 + 1 = 4 * k + 2 := by ring
      rw [hnorm]
      have hnat : (1 : ℕ) ^^^ (4 * k + 1) = 4 * k := by
        rw [Nat.xor_comm]
        have h := hxor_odd (2 * k)
        have e1 : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
        have e2 : 4 * k = 2 * (2 * k) := by ring
        rw [e1, e2]
        exact h
      have hx : Int.xor (1 : ℤ) (((4 * k + 2 : ℕ) : ℤ) - 1) = 4 * (k : ℤ) := by
        have hcast : (((4 * k + 2 : ℕ) : ℤ) - 1) = ((4 * k + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        have hint : Int.xor (1 : ℤ) ((4 * k + 1 : ℕ) : ℤ)
            = (((1 : ℕ) ^^^ (4 * k + 1) : ℕ) : ℤ) := rfl
        rw [hint, hnat]
        push_cast
        ring
      rw [hx]
      push_cast
      have hf2 : ⌊(4 * (k : ℚ) + 2) / 2⌋ = 2 * (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hf4 : ⌊(4 * (k : ℚ) + 2 - 2) / 4⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hc : ⌈(4 * (k : ℚ)) / 4⌉ = (k : ℤ) := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hf2, hf4, hc]
      omega
    · rw [hnr]
      have hnorm : 4 * k + 2 + 1 = 4 * k + 3 := by ring
      rw [hnorm]
      have hnat : (1 : ℕ) ^^^ (4 * k + 2) = 4 * k + 3 := by
        rw [Nat.xor_comm]
        have h := hxor_even (2 * k + 1)
        have e1 : 4 * k + 2 = 2 * (2 * k + 1) := by ring
        have e2 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
        rw [e1, e2]
        exact h
      have hx : Int.xor (1 : ℤ) (((4 * k + 3 : ℕ) : ℤ) - 1) = 4 * (k : ℤ) + 3 := by
        have hcast : (((4 * k + 3 : ℕ) : ℤ) - 1) = ((4 * k + 2 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        have hint : Int.xor (1 : ℤ) ((4 * k + 2 : ℕ) : ℤ)
            = (((1 : ℕ) ^^^ (4 * k + 2) : ℕ) : ℤ) := rfl
        rw [hint, hnat]
        push_cast
        ring
      rw [hx]
      push_cast
      have hf2 : ⌊(4 * (k : ℚ) + 3) / 2⌋ = 2 * (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hf4 : ⌊(4 * (k : ℚ) + 3 - 2) / 4⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hc : ⌈(4 * (k : ℚ) + 3) / 4⌉ = (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hf2, hf4, hc]
      omega
    · rw [hnr]
      have hnorm : 4 * k + 3 + 1 = 4 * k + 4 := by ring
      rw [hnorm]
      have hnat : (1 : ℕ) ^^^ (4 * k + 3) = 4 * k + 2 := by
        rw [Nat.xor_comm]
        have h := hxor_odd (2 * k + 1)
        have e1 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
        have e2 : 4 * k + 2 = 2 * (2 * k + 1) := by ring
        rw [e1, e2]
        exact h
      have hx : Int.xor (1 : ℤ) (((4 * k + 4 : ℕ) : ℤ) - 1) = 4 * (k : ℤ) + 2 := by
        have hcast : (((4 * k + 4 : ℕ) : ℤ) - 1) = ((4 * k + 3 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        have hint : Int.xor (1 : ℤ) ((4 * k + 3 : ℕ) : ℤ)
            = (((1 : ℕ) ^^^ (4 * k + 3) : ℕ) : ℤ) := rfl
        rw [hint, hnat]
        push_cast
        ring
      rw [hx]
      push_cast
      have hf2 : ⌊(4 * (k : ℚ) + 4) / 2⌋ = 2 * (k : ℤ) + 2 := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hf4 : ⌊(4 * (k : ℚ) + 4 - 2) / 4⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have hc : ⌈(4 * (k : ℚ) + 2) / 4⌉ = (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hf2, hf4, hc]
      omega
