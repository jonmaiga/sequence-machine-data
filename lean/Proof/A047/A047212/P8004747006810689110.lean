import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)!]` with `a(0)=0, a(1)=2, a(2)=2` -/
theorem A047212.P8004747006810689110.correct : A047212.P8004747006810689110.Spec := by
  have hf_0 : P8004747006810689110.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 0) (by simp)
    simp at h
    exact h
  have hf_1 : P8004747006810689110.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 1) (by simp)
    simp at h
    exact h
  have hf_2 : P8004747006810689110.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := 2) (by simp)
    simp at h
    exact h
  have hfstep : ∀ n, 3 ≤ n → P8004747006810689110.f1 n = Nat.factorial (P8004747006810689110.f1 (n - 3)) := by
    intro n hn
    have hlen : ([0, 2, 2] : List ℕ).length ≤ n := hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 3))) (n := n) hlen
    have hlt : n - 3 < n := by omega
    simp [hlt] at h
    exact h
  have hf_3 : P8004747006810689110.f1 3 = 1 := by
    rw [hfstep 3 (by omega)]
    simp [hf_0]
  have hfvalB : ∀ N n, n ≤ N → 1 ≤ n → P8004747006810689110.f1 n = 1 ∨ P8004747006810689110.f1 n = 2 := by
    intro N
    induction N with
    | zero =>
        intro n hnN hn1
        exfalso
        omega
    | succ N ihN =>
        intro n hnN hn1
        by_cases hle : n ≤ 2
        · interval_cases n
          · exact Or.inr hf_1
          · exact Or.inr hf_2
        · have hn3 : 3 ≤ n := by omega
          rw [hfstep n hn3]
          by_cases hEq : n = 3
          · subst hEq
            simp [hf_0]
          · rcases ihN (n - 3) (by omega) (by omega) with h | h <;> rw [h] <;> decide
  have hfval : ∀ n, 1 ≤ n → P8004747006810689110.f1 n = 1 ∨ P8004747006810689110.f1 n = 2 := by
    intro n hn
    exact hfvalB n n (Nat.le_refl n) hn
  have hfact : ∀ x : ℕ, x = 1 ∨ x = 2 → Nat.factorial x = x := by
    intro x hx
    rcases hx with rfl | rfl <;> decide
  have hfper : ∀ k, 1 ≤ k → P8004747006810689110.f1 (k + 3) = P8004747006810689110.f1 k := by
    intro k hk
    have h := hfstep (k + 3) (by omega)
    have hk3 : k + 3 - 3 = k := by omega
    rw [hk3] at h
    rw [h]
    exact hfact _ (hfval k hk)
  have hB_0 : A047212.P2417433116165128359.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simp at h
    exact h
  have hB_1 : A047212.P2417433116165128359.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simp at h
    exact h
  have hB_2 : A047212.P2417433116165128359.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simp at h
    exact h
  have hB_3 : A047212.P2417433116165128359.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simp at h
    exact h
  have hBstep : ∀ n, 4 ≤ n → A047212.P2417433116165128359.a n = A047212.P2417433116165128359.a (n - 1) + A047212.P2417433116165128359.a (n - 3) - A047212.P2417433116165128359.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 4, 5] : List ℤ).length ≤ n := hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simp [h1, h3, h4] at h
    exact h
  have hastep : ∀ m, P8004747006810689110.a (m + 1) = P8004747006810689110.a m + P8004747006810689110.f1 (m + 1) := by
    intro m
    simp only [P8004747006810689110.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hmainB : ∀ N n, n ≤ N → (P8004747006810689110.a n : ℤ) = A047212.P2417433116165128359.a n := by
    intro N
    induction N with
    | zero =>
        intro n hnN
        have hn0 : n = 0 := by omega
        subst hn0
        simp [P8004747006810689110.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf_0, hB_0]
    | succ N ihN =>
        intro n hnN
        by_cases hn : n < 4
        · interval_cases n <;> simp [P8004747006810689110.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3, hB_0, hB_1, hB_2, hB_3] <;> norm_num
        · have hn4 : 4 ≤ n := by omega
          have ih1 := ihN (n - 1) (by omega)
          have ih3 := ihN (n - 3) (by omega)
          have ih4 := ihN (n - 4) (by omega)
          have e1 : P8004747006810689110.a n = P8004747006810689110.a (n - 1) + P8004747006810689110.f1 n := by
            have h := hastep (n - 1)
            rw [show n - 1 + 1 = n by omega] at h
            exact h
          have e2 : P8004747006810689110.a (n - 3) = P8004747006810689110.a (n - 4) + P8004747006810689110.f1 (n - 3) := by
            have h := hastep (n - 4)
            rw [show n - 4 + 1 = n - 3 by omega] at h
            exact h
          have e3 : P8004747006810689110.f1 n = P8004747006810689110.f1 (n - 3) := by
            have h := hfper (n - 3) (by omega)
            rw [show n - 3 + 3 = n by omega] at h
            exact h
          rw [hBstep n hn4, ← ih1, ← ih3, ← ih4]
          have e1z : (P8004747006810689110.a n : ℤ) = (P8004747006810689110.a (n - 1) : ℤ) + (P8004747006810689110.f1 n : ℤ) := by exact_mod_cast e1
          have e2z : (P8004747006810689110.a (n - 3) : ℤ) = (P8004747006810689110.a (n - 4) : ℤ) + (P8004747006810689110.f1 (n - 3) : ℤ) := by exact_mod_cast e2
          have e3z : (P8004747006810689110.f1 n : ℤ) = (P8004747006810689110.f1 (n - 3) : ℤ) := by exact_mod_cast e3
          linarith
  have hmain : ∀ n, (P8004747006810689110.a n : ℤ) = A047212.P2417433116165128359.a n := by
    intro n
    exact hmainB n n (Nat.le_refl n)
  intro n
  have h := hmain n
  simp only [A047212, Nat.add_sub_cancel]
  exact h
