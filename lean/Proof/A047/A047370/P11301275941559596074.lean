import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^and(3, a(n-1))]` with `a(0)=2, a(1)=1` -/
theorem A047370.P11301275941559596074.correct : A047370.P11301275941559596074.Spec := by
  unfold P11301275941559596074.Spec
  have hf0 : P11301275941559596074.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1] : List ℕ)
      (fun n f1 => 2 ^ Nat.land 3 (f1 (n - 1))) (n := 0) (by decide)
    simpa [P11301275941559596074.f1] using h
  have hf1 : P11301275941559596074.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1] : List ℕ)
      (fun n f1 => 2 ^ Nat.land 3 (f1 (n - 1))) (n := 1) (by decide)
    simpa [P11301275941559596074.f1] using h
  have hf_rec : ∀ n, 2 ≤ n →
      P11301275941559596074.f1 n = 2 ^ Nat.land 3 (P11301275941559596074.f1 (n - 1)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 1] : List ℕ)
      (fun n f1 => 2 ^ Nat.land 3 (f1 (n - 1))) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [P11301275941559596074.f1, hlt] using h
  have hf2 : P11301275941559596074.f1 2 = 2 := by
    have h := hf_rec 2 (by norm_num)
    rw [show (2 : ℕ) - 1 = 1 by norm_num, hf1] at h
    rw [h]
    decide
  have hf3 : P11301275941559596074.f1 3 = 4 := by
    have h := hf_rec 3 (by norm_num)
    rw [show (3 : ℕ) - 1 = 2 by norm_num, hf2] at h
    rw [h]
    decide
  have hb0 : P11008166849489389461.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P11008166849489389461.a] using h
  have hb1 : P11008166849489389461.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P11008166849489389461.a] using h
  have hb2 : P11008166849489389461.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P11008166849489389461.a] using h
  have hb3 : P11008166849489389461.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P11008166849489389461.a] using h
  have hb_rec : ∀ n, 4 ≤ n → P11008166849489389461.a n =
      P11008166849489389461.a (n - 1) + P11008166849489389461.a (n - 3) -
        P11008166849489389461.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P11008166849489389461.a, h1, h3, h4] using h
  have hf_mem : ∀ n, P11301275941559596074.f1 (n + 1) = 1 ∨
      P11301275941559596074.f1 (n + 1) = 2 ∨ P11301275941559596074.f1 (n + 1) = 4 := by
    intro n
    induction n with
    | zero => simp [hf1]
    | succ n ih =>
      have e : P11301275941559596074.f1 (n + 1 + 1) =
          2 ^ Nat.land 3 (P11301275941559596074.f1 (n + 1)) := by
        have h := hf_rec (n + 1 + 1) (by omega)
        rwa [show n + 1 + 1 - 1 = n + 1 by omega] at h
      rw [e]
      rcases ih with h | h | h <;> rw [h] <;> decide
  have hf_period : ∀ m, 1 ≤ m →
      P11301275941559596074.f1 (m + 3) = P11301275941559596074.f1 m := by
    intro m hm
    have hm_mem : P11301275941559596074.f1 m = 1 ∨
        P11301275941559596074.f1 m = 2 ∨ P11301275941559596074.f1 m = 4 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact hf_mem k
    have e1 : P11301275941559596074.f1 (m + 1) =
        2 ^ Nat.land 3 (P11301275941559596074.f1 m) := by
      have h := hf_rec (m + 1) (by omega)
      rwa [show m + 1 - 1 = m by omega] at h
    have e2 : P11301275941559596074.f1 (m + 2) =
        2 ^ Nat.land 3 (P11301275941559596074.f1 (m + 1)) := by
      have h := hf_rec (m + 2) (by omega)
      rwa [show m + 2 - 1 = m + 1 by omega] at h
    have e3 : P11301275941559596074.f1 (m + 3) =
        2 ^ Nat.land 3 (P11301275941559596074.f1 (m + 2)) := by
      have h := hf_rec (m + 3) (by omega)
      rwa [show m + 3 - 1 = m + 2 by omega] at h
    rw [e3, e2, e1]
    rcases hm_mem with h | h | h <;> rw [h] <;> decide
  have ha_def : ∀ n, P11301275941559596074.a n =
      ∑ j ∈ Finset.range (n + 1), P11301275941559596074.f1 j := by
    intro n
    simp [P11301275941559596074.a]
  have ha_step : ∀ k, 1 ≤ k → P11301275941559596074.a k =
      P11301275941559596074.a (k - 1) + P11301275941559596074.f1 k := by
    intro k hk
    rw [ha_def k, ha_def (k - 1), show k - 1 + 1 = k by omega, Finset.sum_range_succ]
  have ha0 : P11301275941559596074.a 0 = 2 := by
    simp [ha_def 0, hf0]
  have ha1 : P11301275941559596074.a 1 = 3 := by
    have h := ha_step 1 (by norm_num)
    rw [show (1 : ℕ) - 1 = 0 by norm_num, ha0, hf1] at h
    omega
  have ha2 : P11301275941559596074.a 2 = 5 := by
    have h := ha_step 2 (by norm_num)
    rw [show (2 : ℕ) - 1 = 1 by norm_num, ha1, hf2] at h
    omega
  have ha3 : P11301275941559596074.a 3 = 9 := by
    have h := ha_step 3 (by norm_num)
    rw [show (3 : ℕ) - 1 = 2 by norm_num, ha2, hf3] at h
    omega
  have key : ∀ n, (P11301275941559596074.a n : ℤ) = P11008166849489389461.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : 4 ≤ n
      · have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hstepn : P11301275941559596074.a n =
            P11301275941559596074.a (n - 1) + P11301275941559596074.f1 n :=
          ha_step n (by omega)
        have hstep3 : P11301275941559596074.a (n - 3) =
            P11301275941559596074.a (n - 4) + P11301275941559596074.f1 (n - 3) := by
          have h := ha_step (n - 3) (by omega)
          rwa [show n - 3 - 1 = n - 4 by omega] at h
        have hper : P11301275941559596074.f1 n = P11301275941559596074.f1 (n - 3) := by
          have h := hf_period (n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at h
        have hnZ : (P11301275941559596074.a n : ℤ) =
            (P11301275941559596074.a (n - 1) : ℤ) + (P11301275941559596074.f1 n : ℤ) := by
          exact_mod_cast hstepn
        have h3Z : (P11301275941559596074.a (n - 3) : ℤ) =
            (P11301275941559596074.a (n - 4) : ℤ) + (P11301275941559596074.f1 (n - 3) : ℤ) := by
          exact_mod_cast hstep3
        have hpZ : (P11301275941559596074.f1 n : ℤ) =
            (P11301275941559596074.f1 (n - 3) : ℤ) := by
          exact_mod_cast hper
        rw [hb_rec n hn4, ← ih1, ← ih3, ← ih4]
        linarith
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [ha0, hb0]; norm_num
        · rw [ha1, hb1]; norm_num
        · rw [ha2, hb2]; norm_num
        · rw [ha3, hb3]; norm_num
  intro n
  rw [key n]
  simp [A047370]
