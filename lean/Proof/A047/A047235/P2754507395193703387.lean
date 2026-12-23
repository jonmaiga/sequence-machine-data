import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, 3*n)+1` -/
theorem A047235.P2754507395193703387.correct : A047235.P2754507395193703387.Spec := by
  have hlor_even : ∀ q : ℕ, Nat.lor 1 (2 * q) = 2 * q + 1 := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hm1 : (2 * q) % 2 = 0 := by omega
      have hm2 : (2 * q + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, hm1, hm2]
    | succ j =>
      have hd1 : 2 * q / 2 = q := by omega
      have hd2 : (2 * q + 1) / 2 = q := by omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      have h2 : Nat.testBit (2 * q) (j + 1) = Nat.testBit q j := by
        simp [Nat.testBit_succ, hd1]
      have h3 : Nat.testBit (2 * q + 1) (j + 1) = Nat.testBit q j := by
        simp [Nat.testBit_succ, hd2]
      simp [Nat.testBit_lor, h1, h2, h3]
  have hlor_odd : ∀ q : ℕ, Nat.lor 1 (2 * q + 1) = 2 * q + 1 := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hm : (2 * q + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, hm]
    | succ j =>
      have hd : (2 * q + 1) / 2 = q := by omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      have h3 : Nat.testBit (2 * q + 1) (j + 1) = Nat.testBit q j := by
        simp [Nat.testBit_succ, hd]
      simp [Nat.testBit_lor, h1, h3]
  have key : ∀ n, (P2754507395193703387.a n : ℤ) =
      A047235.P5560758299185322021.a n := by
    intro n
    induction n with
    | zero =>
      have h0rec := SequenceMachineLib.rec_of_lt [2]
        (fun n a => (6 * (n : ℤ)) - a (n - 1)) (n := 0) (by simp)
      have h0 : A047235.P5560758299185322021.a 0 = 2 := by
        simpa [A047235.P5560758299185322021.a] using h0rec
      simp only [P2754507395193703387.a, SequenceMachineLib.memo_apply]
      rw [h0]
      simp
    | succ k ih =>
      have hrec := SequenceMachineLib.rec_of_le [2]
        (fun n a => (6 * (n : ℤ)) - a (n - 1)) (n := k + 1) (by simp)
      have hstep : A047235.P5560758299185322021.a (k + 1) =
          (6 * ((k + 1 : ℕ) : ℤ)) - A047235.P5560758299185322021.a k := by
        simp only [A047235.P5560758299185322021.a]
        rw [hrec]
        simp [show k < k + 1 by omega]
      simp only [P2754507395193703387.a, SequenceMachineLib.memo_apply,
        Nat.succ_eq_add_one]
      rw [hstep, ← ih]
      simp only [P2754507395193703387.a, SequenceMachineLib.memo_apply]
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨q, rfl⟩ := hk
        have e1 : Nat.lor 1 (3 * (q + q)) = 3 * (q + q) + 1 := by
          have ee : 3 * (q + q) = 2 * (3 * q) := by ring
          rw [ee, hlor_even]
        have e2 : Nat.lor 1 (3 * (q + q + 1)) = 3 * (q + q + 1) := by
          have ee : 3 * (q + q + 1) = 2 * (3 * q + 1) + 1 := by ring
          rw [ee, hlor_odd]
        rw [e1, e2]
        push_cast
        ring
      · obtain ⟨q, rfl⟩ := hk
        have e1 : Nat.lor 1 (3 * (2 * q + 1)) = 3 * (2 * q + 1) := by
          have ee : 3 * (2 * q + 1) = 2 * (3 * q + 1) + 1 := by ring
          rw [ee, hlor_odd]
        have e2 : Nat.lor 1 (3 * (2 * q + 1 + 1)) = 3 * (2 * q + 1 + 1) + 1 := by
          have ee : 3 * (2 * q + 1 + 1) = 2 * (3 * (q + 1)) := by ring
          rw [ee, hlor_even]
        rw [e1, e2]
        push_cast
        ring
  unfold P2754507395193703387.Spec
  intro n
  have hAn : A047235 (n + 1) = A047235.P5560758299185322021.a n := by
    simp [A047235]
  rw [hAn]
  exact key n
