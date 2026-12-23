import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, (n+1)%3)]-1` -/
theorem A047277.P13944859307243138898.correct : A047277.P13944859307243138898.Spec := by
  intro n
  have hfper : ∀ j : ℕ, P13944859307243138898.f1 (j + 3) =
      P13944859307243138898.f1 j := by
    intro j
    have hmod : (j + 3 + 1) % 3 = (j + 1) % 3 := by omega
    simp only [P13944859307243138898.f1, SequenceMachineLib.memo_apply]
    rw [hmod]
  have hdiff : ∀ m : ℕ, 1 ≤ m →
      P13944859307243138898.a m - P13944859307243138898.a (m - 1) =
        (P13944859307243138898.f1 m : ℤ) := by
    intro m hm
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    simp only [P13944859307243138898.a, SequenceMachineLib.memo_apply]
    rw [hm1, Finset.sum_range_succ]
    push_cast
    ring
  have key : ∀ k : ℕ, P13944859307243138898.a k =
      A047277.P1341365108916588062.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;>
          simp [P13944859307243138898.a, P13944859307243138898.f1,
            A047277.P1341365108916588062.a, SequenceMachineLib.rec_of_lt] <;>
          norm_num
      · have hk4 : 4 ≤ k := by omega
        have hCrec : A047277.P1341365108916588062.a k =
            A047277.P1341365108916588062.a (k - 1) +
              A047277.P1341365108916588062.a (k - 3) -
                A047277.P1341365108916588062.a (k - 4) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 6, 7]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hk4
          have h1 : k - 1 < k := by omega
          have h3 : k - 3 < k := by omega
          have h4 : k - 4 < k := by omega
          simp only [A047277.P1341365108916588062.a]
          rw [h]
          simp [h1, h3, h4]
        have hd1 := hdiff k (by omega)
        have hd2 := hdiff (k - 3) (by omega)
        have hk34 : k - 3 - 1 = k - 4 := by omega
        rw [hk34] at hd2
        have hper : P13944859307243138898.f1 k =
            P13944859307243138898.f1 (k - 3) := by
          have hp := hfper (k - 3)
          have hk3 : k - 3 + 3 = k := by omega
          rw [hk3] at hp
          exact hp
        have hBrec : P13944859307243138898.a k =
            P13944859307243138898.a (k - 1) +
              P13944859307243138898.a (k - 3) -
                P13944859307243138898.a (k - 4) := by
          have hperZ : (P13944859307243138898.f1 k : ℤ) =
              (P13944859307243138898.f1 (k - 3) : ℤ) := by
            exact_mod_cast hper
          linarith [hd1, hd2, hperZ]
        rw [hBrec, hCrec, ih (k - 1) (by omega), ih (k - 3) (by omega),
          ih (k - 4) (by omega)]
  have hkn := key n
  simp only [A047277, Nat.add_sub_cancel]
  exact hkn
