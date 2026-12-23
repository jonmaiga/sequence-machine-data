import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047215(n)-A057353(n)` -/
theorem A047379.P7254610851610941675.correct : A047379.P7254610851610941675.Spec := by
  intro n
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    omega
  set k := n / 4 with hk_def
  simp only [A047379.P7254610851610941675.a, A047215, A057353, A047379, A047379.P17549480005259058231.a, A047215.P13086733239284223739.a, A057353.P5446917952044927138.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rcases hmod with hm | hm | hm | hm
  · have hn : n = 4 * k + 0 := by omega
    have hnQ : (n : ℚ) = 4 * (k : ℚ) := by exact_mod_cast hn
    have hA : ⌊(5 * (n : ℚ)) / 2⌋ = 10 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hB : ⌊(3 * (n : ℚ)) / 4⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hC : ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 4⌋ = 7 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hA, hB, hC]
    ring
  · have hn : n = 4 * k + 1 := by omega
    have hnQ : (n : ℚ) = 4 * (k : ℚ) + 1 := by exact_mod_cast hn
    have hA : ⌊(5 * (n : ℚ)) / 2⌋ = 10 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hB : ⌊(3 * (n : ℚ)) / 4⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hC : ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 4⌋ = 7 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hA, hB, hC]
    ring
  · have hn : n = 4 * k + 2 := by omega
    have hnQ : (n : ℚ) = 4 * (k : ℚ) + 2 := by exact_mod_cast hn
    have hA : ⌊(5 * (n : ℚ)) / 2⌋ = 10 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hB : ⌊(3 * (n : ℚ)) / 4⌋ = 3 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hC : ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 4⌋ = 7 * (k : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hA, hB, hC]
    ring
  · have hn : n = 4 * k + 3 := by omega
    have hnQ : (n : ℚ) = 4 * (k : ℚ) + 3 := by exact_mod_cast hn
    have hA : ⌊(5 * (n : ℚ)) / 2⌋ = 10 * (k : ℤ) + 7 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hB : ⌊(3 * (n : ℚ)) / 4⌋ = 3 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hC : ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 4⌋ = 7 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hA, hB, hC]
    ring
