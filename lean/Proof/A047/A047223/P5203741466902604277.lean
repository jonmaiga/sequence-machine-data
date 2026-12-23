import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=6` -/
theorem A047223.P5203741466902604277.correct : A047223.P5203741466902604277.Spec := by
  unfold A047223.P5203741466902604277.Spec
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have hmod : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    have hdm : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      have h := Nat.div_add_mod m 3
      have hq : (((3 * (m / 3) + m % 3 : ℕ)) : ℚ) = (m : ℚ) := by exact_mod_cast h
      push_cast at hq
      linarith
    have hmod0 : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) := by positivity
    have hmod3 : ((m % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmod
    have hcast : (((m / 3 : ℕ) : ℤ) : ℚ) = ((m / 3 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [Int.floor_eq_iff, hcast]
    constructor <;> linarith
  have htarget : ∀ n, A047223 (n + 1) =
      2 * ((n / 3 : ℕ) : ℤ) + ((n : ℤ) + 1) := by
    intro n
    show A047223.P7534616584620956338.a (n + 1 - 1) =
      2 * ((n / 3 : ℕ) : ℤ) + ((n : ℤ) + 1)
    rw [Nat.add_sub_cancel]
    unfold A047223.P7534616584620956338.a
    simp only [SequenceMachineLib.memo_apply, hfloor n, Nat.cast_add, Nat.cast_one]
  have ha0 : A047223.P5203741466902604277.a 0 = 1 := by
    exact SequenceMachineLib.rec_of_lt ([1, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have ha1 : A047223.P5203741466902604277.a 1 = 2 := by
    exact SequenceMachineLib.rec_of_lt ([1, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have ha2 : A047223.P5203741466902604277.a 2 = 3 := by
    exact SequenceMachineLib.rec_of_lt ([1, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have ha3 : A047223.P5203741466902604277.a 3 = 6 := by
    exact SequenceMachineLib.rec_of_lt ([1, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hrec : ∀ n, 4 ≤ n →
      A047223.P5203741466902604277.a n =
        A047223.P5203741466902604277.a (n - 1) +
          A047223.P5203741466902604277.a (n - 3) -
            A047223.P5203741466902604277.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show ([1, 2, 3, 6] : List ℤ).length ≤ n by simpa using hn)
    unfold A047223.P5203741466902604277.a
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have key : ∀ n, A047223.P5203741466902604277.a n =
      2 * ((n / 3 : ℕ) : ℤ) + ((n : ℤ) + 1) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [ha0, ha1, ha2, ha3]
    · have hn4 : 4 ≤ n := by omega
      rw [hrec n hn4, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
      omega
  intro n
  rw [key n, htarget n]
