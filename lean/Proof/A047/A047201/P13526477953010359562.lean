import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047201.P13526477953010359562.correct : A047201.P13526477953010359562.Spec := by
  have hf : ∀ n, P13526477953010359562.f1 n =
        if n = 0 then 1 else if n % 4 = 0 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on
    next n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          unfold P13526477953010359562.f1 <;>
          rw [SequenceMachineLib.rec_of_lt [1, 1, 1, 1, 2]
            (fun n f1 => f1 (n - 4)) (by decide)] <;> rfl
      · have hn5 : 5 ≤ n := by omega
        have hrec : P13526477953010359562.f1 n =
            P13526477953010359562.f1 (n - 4) := by
          unfold P13526477953010359562.f1
          rw [SequenceMachineLib.rec_of_le [1, 1, 1, 1, 2]
            (fun n f1 => f1 (n - 4)) (by simpa using hn5)]
          simp [show n - 4 < n by omega]
        rw [hrec, ih (n - 4) (by omega)]
        have hmod : (n - 4) % 4 = n % 4 := by omega
        rw [if_neg (by omega : ¬ n - 4 = 0),
          if_neg (by omega : ¬ n = 0), hmod]
  have ha : ∀ n, P13526477953010359562.a n = n + 1 + n / 4 := by
    intro n
    induction n with
    | zero =>
      simp [P13526477953010359562.a, hf 0]
    | succ n ih =>
      show P13526477953010359562.a (n + 1) = n + 1 + 1 + (n + 1) / 4
      have hsum : P13526477953010359562.a (n + 1) =
          P13526477953010359562.a n + P13526477953010359562.f1 (n + 1) := by
        simp only [P13526477953010359562.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ]
      rw [hsum, ih, hf (n + 1), if_neg (by omega : ¬ n + 1 = 0)]
      by_cases hm : (n + 1) % 4 = 0
      · rw [if_pos hm]
        omega
      · rw [if_neg hm]
        omega
  intro n
  have hfloor : ⌊((n : ℚ) + 4) / 4⌋ = ((n / 4 : ℕ) : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    have hdecomp : ((n / 4 : ℕ) : ℚ) * 4 + ((n % 4 : ℕ) : ℚ) = (n : ℚ) := by
      have h := Nat.div_add_mod n 4
      have h' : ((4 * (n / 4) + n % 4 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast h
      push_cast at h'
      linarith [h']
    have hmodlt : ((n % 4 : ℕ) : ℚ) < 4 := by
      exact_mod_cast Nat.mod_lt n (by norm_num : 0 < 4)
    have hmodnn : (0 : ℚ) ≤ ((n % 4 : ℕ) : ℚ) := by positivity
    constructor
    · simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      linarith [hdecomp, hmodnn]
    · simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      linarith [hdecomp, hmodlt]
  rw [ha n]
  simp only [A047201, A047201.P7922111329250007855.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  simp only [Nat.cast_add, Nat.cast_one]
  ring
