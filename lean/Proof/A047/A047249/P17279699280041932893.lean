import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(gcd(3, n), 2)]+n` -/
theorem A047249.P17279699280041932893.correct : A047249.P17279699280041932893.Spec := by
  have hf0 : P17279699280041932893.f1 0 = 3 := by
    simp only [P17279699280041932893.f1, SequenceMachineLib.memo_apply]
    decide
  have hf1 : P17279699280041932893.f1 1 = 0 := by
    simp only [P17279699280041932893.f1, SequenceMachineLib.memo_apply]
    decide
  have hf2 : P17279699280041932893.f1 2 = 0 := by
    simp only [P17279699280041932893.f1, SequenceMachineLib.memo_apply]
    decide
  have hf3 : P17279699280041932893.f1 3 = 3 := by
    simp only [P17279699280041932893.f1, SequenceMachineLib.memo_apply]
    decide
  have hpos : ∀ x : ℕ, 0 < Nat.gcd 3 x := by
    intro x
    apply Nat.pos_of_ne_zero
    intro h
    have h2 := Nat.gcd_eq_zero_iff.mp h
    simp at h2
  have hgcd : ∀ x : ℕ, Nat.gcd 3 x = 1 ∨ Nat.gcd 3 x = 3 := by
    intro x
    exact (Nat.dvd_prime (show Nat.Prime 3 by norm_num)).mp (Nat.gcd_dvd_left 3 x)
  have hfper : ∀ n : ℕ, P17279699280041932893.f1 (n + 3) = P17279699280041932893.f1 n := by
    intro n
    have hg : Nat.gcd 3 (n + 3) = Nat.gcd 3 n := by
      by_cases hdvd : 3 ∣ n
      · have hdvd2 : 3 ∣ n + 3 := dvd_add hdvd dvd_rfl
        have e1 : Nat.gcd 3 n = 3 :=
          le_antisymm (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 3 n))
            (Nat.le_of_dvd (hpos n) (Nat.dvd_gcd dvd_rfl hdvd))
        have e2 : Nat.gcd 3 (n + 3) = 3 :=
          le_antisymm (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 3 (n + 3)))
            (Nat.le_of_dvd (hpos (n + 3)) (Nat.dvd_gcd dvd_rfl hdvd2))
        rw [e1, e2]
      · have hdvd2 : ¬ 3 ∣ n + 3 := by
          intro h
          obtain ⟨k, hk⟩ := h
          apply hdvd
          exact ⟨k - 1, by omega⟩
        have e1 : Nat.gcd 3 n = 1 := by
          rcases hgcd n with h | h
          · exact h
          · exfalso
            apply hdvd
            have hd := Nat.gcd_dvd_right 3 n
            rwa [h] at hd
        have e2 : Nat.gcd 3 (n + 3) = 1 := by
          rcases hgcd (n + 3) with h | h
          · exact h
          · exfalso
            apply hdvd2
            have hd := Nat.gcd_dvd_right 3 (n + 3)
            rwa [h] at hd
        rw [e1, e2]
    simp only [P17279699280041932893.f1, SequenceMachineLib.memo_apply]
    rw [hg]
  have ha_succ : ∀ n : ℕ, P17279699280041932893.a (n + 1) = P17279699280041932893.a n + P17279699280041932893.f1 (n + 1) + 1 := by
    intro n
    simp only [P17279699280041932893.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ _ (n + 1)]
    ring
  have ha0 : P17279699280041932893.a 0 = 3 := by
    simp [P17279699280041932893.a, hf0]
  have ha1 : P17279699280041932893.a 1 = 4 := by
    have h := ha_succ 0
    have heq : (0 + 1 : ℕ) = 1 := by decide
    simp only [heq, ha0, hf1] at h
    omega
  have ha2 : P17279699280041932893.a 2 = 5 := by
    have h := ha_succ 1
    have heq : (1 + 1 : ℕ) = 2 := by decide
    simp only [heq, ha1, hf2] at h
    omega
  have ha3 : P17279699280041932893.a 3 = 9 := by
    have h := ha_succ 2
    have heq : (2 + 1 : ℕ) = 3 := by decide
    simp only [heq, ha2, hf3] at h
    omega
  have hb0 : P13199548698468958868.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [(3 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P13199548698468958868.a] using h
  have hb1 : P13199548698468958868.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [(3 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P13199548698468958868.a] using h
  have hb2 : P13199548698468958868.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [(3 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P13199548698468958868.a] using h
  have hb3 : P13199548698468958868.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [(3 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P13199548698468958868.a] using h
  have hrec : ∀ n : ℕ, 4 ≤ n → P13199548698468958868.a n = P13199548698468958868.a (n - 1) + P13199548698468958868.a (n - 3) - P13199548698468958868.a (n - 4) := by
    intro n hn
    have hlen : [(3 : ℤ), 4, 5, 9].length ≤ n := by
      show 4 ≤ n
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [(3 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [P13199548698468958868.a]
    rw [h]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
  have key : ∀ n : ℕ, (P17279699280041932893.a n : ℤ) = P13199548698468958868.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · push_neg at hn
        have hA_nat : P17279699280041932893.a n = P17279699280041932893.a (n - 1) + P17279699280041932893.f1 n + 1 := by
          have h := ha_succ (n - 1)
          rwa [show (n - 1) + 1 = n by omega] at h
        have hC_nat : P17279699280041932893.a (n - 3) = P17279699280041932893.a (n - 4) + P17279699280041932893.f1 (n - 3) + 1 := by
          have h := ha_succ (n - 4)
          rwa [show (n - 4) + 1 = n - 3 by omega] at h
        have hf_eq : P17279699280041932893.f1 n = P17279699280041932893.f1 (n - 3) := by
          have h := hfper (n - 3)
          rwa [show (n - 3) + 3 = n by omega] at h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        rw [hrec n (by omega), ← ih1, ← ih3, ← ih4]
        have hA : (P17279699280041932893.a n : ℤ) = (P17279699280041932893.a (n - 1) : ℤ) + (P17279699280041932893.f1 n : ℤ) + 1 := by
          exact_mod_cast hA_nat
        have hC : (P17279699280041932893.a (n - 3) : ℤ) = (P17279699280041932893.a (n - 4) : ℤ) + (P17279699280041932893.f1 (n - 3) : ℤ) + 1 := by
          exact_mod_cast hC_nat
        have hf_eqz : (P17279699280041932893.f1 n : ℤ) = (P17279699280041932893.f1 (n - 3) : ℤ) := by
          exact_mod_cast hf_eq
        linarith
  intro n
  exact key n
