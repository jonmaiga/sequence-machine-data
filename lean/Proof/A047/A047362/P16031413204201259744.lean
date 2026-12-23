import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=5, a(4)=9` -/
theorem A047362.P16031413204201259744.correct : A047362.P16031413204201259744.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have hdiv : 4 * (k / 4) + k % 4 = k := by
      have h := Nat.mod_add_div k 4
      omega
    have hkq : (4 : ℚ) * ((k / 4 : ℕ) : ℚ) + ((k % 4 : ℕ) : ℚ) = (k : ℚ) := by
      exact_mod_cast hdiv
    have hmod : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    have hmodq : ((k % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hmod
    have hmod0 : (0 : ℚ) ≤ ((k % 4 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le (k % 4)
    simp only [Int.cast_natCast]
    constructor
    · linarith
    · linarith
  have hf : ∀ k : ℕ, A047362 (k + 1) = (k : ℤ) + 2 + 3 * ((k / 4 : ℕ) : ℤ) := by
    intro k
    show ((k : ℤ) + 2) + 3 * ⌊(k : ℚ) / 4⌋ = (k : ℤ) + 2 + 3 * ((k / 4 : ℕ) : ℤ)
    rw [hfloor k]
  have hs0 : P16031413204201259744.a 0 = 2 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by decide)
  have hs1 : P16031413204201259744.a 1 = 3 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by decide)
  have hs2 : P16031413204201259744.a 2 = 4 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by decide)
  have hs3 : P16031413204201259744.a 3 = 5 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by decide)
  have hs4 : P16031413204201259744.a 4 = 9 :=
    SequenceMachineLib.rec_of_lt ([2, 3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by decide)
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [hs0, hs1, hs2, hs3, hs4, hf]
  · have hn5 : 5 ≤ n := by omega
    have hstep : P16031413204201259744.a n = P16031413204201259744.a (n - 1) + P16031413204201259744.a (n - 4) - P16031413204201259744.a (n - 5) := by
      have h1 : n - 1 < n := by omega
      have h4 : n - 4 < n := by omega
      have h5lt : n - 5 < n := by omega
      have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn5)
      unfold P16031413204201259744.a
      rw [h]
      simp [h1, h4, h5lt]
    rw [hstep, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega), hf n, hf (n - 1), hf (n - 4), hf (n - 5)]
    have dn : ((n % 4 : ℕ) : ℤ) + 4 * ((n / 4 : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.mod_add_div n 4
    have dn1 : (((n - 1) % 4 : ℕ) : ℤ) + 4 * (((n - 1) / 4 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_add_div (n - 1) 4
    have dn4 : (((n - 4) % 4 : ℕ) : ℤ) + 4 * (((n - 4) / 4 : ℕ) : ℤ) = ((n - 4 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_add_div (n - 4) 4
    have dn5 : (((n - 5) % 4 : ℕ) : ℤ) + 4 * (((n - 5) / 4 : ℕ) : ℤ) = ((n - 5 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_add_div (n - 5) 4
    have rn : ((n % 4 : ℕ) : ℤ) < 4 := by
      exact_mod_cast Nat.mod_lt n (by norm_num)
    have rn1 : (((n - 1) % 4 : ℕ) : ℤ) < 4 := by
      exact_mod_cast Nat.mod_lt (n - 1) (by norm_num)
    have rn4 : (((n - 4) % 4 : ℕ) : ℤ) < 4 := by
      exact_mod_cast Nat.mod_lt (n - 4) (by norm_num)
    have rn5 : (((n - 5) % 4 : ℕ) : ℤ) < 4 := by
      exact_mod_cast Nat.mod_lt (n - 5) (by norm_num)
    omega
