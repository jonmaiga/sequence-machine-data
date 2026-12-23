import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(1, 5*n)/2)` -/
theorem A047216.P16408531522438961749.correct : A047216.P16408531522438961749.Spec := by
  intro n
  have h_even_xor : ∀ t : ℕ, Nat.xor 1 (2 * t) = 2 * t + 1 := by
    intro t
    simpa [Nat.xor_comm] using (Nat.xor_one_of_even ⟨t, by ring⟩ : Nat.xor (2 * t) 1 = 2 * t + 1)
  have h_odd_xor : ∀ t : ℕ, Nat.xor 1 (2 * t + 1) = 2 * t := by
    intro t
    simpa [Nat.xor_comm] using (Nat.xor_one_of_odd ⟨t, rfl⟩ : Nat.xor (2 * t + 1) 1 = 2 * t + 1 - 1)
  have hceil_succ : ∀ t : ℕ, ⌈(((2 * t + 1 : ℕ) : ℚ)) / 2⌉ = (t : ℤ) + 1 := by
    intro t
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hceil_even : ∀ t : ℕ, ⌈(((2 * t : ℕ) : ℚ)) / 2⌉ = (t : ℤ) := by
    intro t
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have key : ∀ n : ℕ, ⌈(Nat.xor 1 (5 * n) : ℚ) / 2⌉ = A047216.P8081485729369326129.a n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn0 : n = 0
    · subst hn0
      have hb0 : A047216.P8081485729369326129.a 0 = 1 := by
        have h := SequenceMachineLib.rec_of_lt [(1 : ℤ)] (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) (show (0 : ℕ) < ([(1 : ℤ)]).length by decide)
        simpa [A047216.P8081485729369326129.a] using h
      rw [hb0]
      have e : Nat.xor 1 (5 * 0) = 2 * 0 + 1 := by simpa using h_even_xor 0
      rw [e, hceil_succ 0]
      norm_num
    · have hn : 1 ≤ n := by omega
      have hb : A047216.P8081485729369326129.a n = (5 * (n + 1) : ℤ) - A047216.P8081485729369326129.a (n - 1) - 7 := by
        have h := SequenceMachineLib.rec_of_le [(1 : ℤ)] (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) (show ([(1 : ℤ)]).length ≤ n by simpa using hn)
        simpa [A047216.P8081485729369326129.a, show n - 1 < n by omega] using h
      have ihp := ih (n - 1) (by omega)
      rw [hb, ← ihp]
      rcases Nat.even_or_odd n with hev | hod
      · obtain ⟨k, hk⟩ := hev
        rcases k with _ | k
        · simp at hk; omega
        · have hxor_n : Nat.xor 1 (5 * n) = 2 * (5 * k + 5) + 1 := by
            have e : 5 * n = 2 * (5 * k + 5) := by omega
            rw [e]; exact h_even_xor _
          have hxor_p : Nat.xor 1 (5 * (n - 1)) = 2 * (5 * k + 2) := by
            have e : 5 * (n - 1) = 2 * (5 * k + 2) + 1 := by omega
            rw [e]; exact h_odd_xor _
          rw [hxor_n, hxor_p, hceil_succ, hceil_even]
          have hn_int : (n : ℤ) = 2 * (k : ℤ) + 2 := by omega
          rw [hn_int]
          push_cast
          ring
      · obtain ⟨k, hk⟩ := hod
        have hxor_n : Nat.xor 1 (5 * n) = 2 * (5 * k + 2) := by
          have e : 5 * n = 2 * (5 * k + 2) + 1 := by omega
          rw [e]; exact h_odd_xor _
        have hxor_p : Nat.xor 1 (5 * (n - 1)) = 2 * (5 * k) + 1 := by
          have e : 5 * (n - 1) = 2 * (5 * k) := by omega
          rw [e]; exact h_even_xor _
        rw [hxor_n, hxor_p, hceil_even, hceil_succ]
        have hn_int : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
        rw [hn_int]
        push_cast
        ring
  simp only [P16408531522438961749.a, A047216, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact key n
