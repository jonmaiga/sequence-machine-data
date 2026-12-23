import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*ceil(n/3)+n` -/
theorem A047205.P1842566336793240775.correct : A047205.P1842566336793240775.Spec := by
  intro n
  have hceil : ∀ k : ℕ, ⌈(k : ℚ) / 3⌉ = (((k + 2) / 3 : ℕ) : ℤ) := by
    intro k
    rw [Int.ceil_eq_iff]
    have h1 : k ≤ 3 * ((k + 2) / 3) := by omega
    have h2 : 3 * ((k + 2) / 3) ≤ k + 2 := by omega
    have h1q : (k : ℚ) ≤ 3 * (((k + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h1
    have h2q : (3 : ℚ) * (((k + 2) / 3 : ℕ) : ℚ) ≤ (k : ℚ) + 2 := by exact_mod_cast h2
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have key : ∀ m : ℕ, P15681585372041631801.a m = 2 * ⌈(m : ℚ) / 3⌉ + (m : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH
    by_cases hm : m < 4
    · interval_cases m <;> norm_num [P15681585372041631801.a, SequenceMachineLib.rec_of_lt, hceil]
    · have hm4 : 4 ≤ m := by omega
      have hlen : ([0, 3, 4, 5] : List ℤ).length ≤ m := by simpa using hm4
      have hrec : P15681585372041631801.a m =
          P15681585372041631801.a (m - 1) + P15681585372041631801.a (m - 3) -
            P15681585372041631801.a (m - 4) := by
        have hstep := SequenceMachineLib.rec_of_le ([0, 3, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
        simp only [P15681585372041631801.a]
        rw [hstep]
        simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
      rw [hrec, IH (m - 1) (by omega), IH (m - 3) (by omega), IH (m - 4) (by omega),
        hceil m, hceil (m - 1), hceil (m - 3), hceil (m - 4)]
      have e1 : (m - 1 + 2) / 3 = (m - 4 + 2) / 3 + 1 := by omega
      have e2 : (m - 3 + 2) / 3 + 1 = (m + 2) / 3 := by omega
      have e1z : (((m - 1 + 2) / 3 : ℕ) : ℤ) = (((m - 4 + 2) / 3 : ℕ) : ℤ) + 1 := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) e1
        push_cast at h
        exact h
      have e2z : (((m - 3 + 2) / 3 : ℕ) : ℤ) + 1 = (((m + 2) / 3 : ℕ) : ℤ) := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) e2
        push_cast at h
        exact h
      have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have c3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
      have c4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
      rw [c1, c3, c4]
      omega
  simp only [P1842566336793240775.a, SequenceMachineLib.memo_apply, A047205, Nat.add_sub_cancel]
  exact (key n).symm
