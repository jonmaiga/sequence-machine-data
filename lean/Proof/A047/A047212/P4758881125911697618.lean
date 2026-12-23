import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, (n+1)%3)]-1` -/
theorem A047212.P4758881125911697618.correct : A047212.P4758881125911697618.Spec := by
  have hf : ∀ j : ℕ, P4758881125911697618.f1 j = Nat.gcd 2 ((j + 1) % 3) := by
    intro j
    simp [P4758881125911697618.f1]
  have ha_eq : ∀ n : ℕ, P4758881125911697618.a n =
      ((∑ j ∈ Finset.range (n + 1), P4758881125911697618.f1 j : ℕ) : ℤ) - 1 := by
    intro n
    simp only [P4758881125911697618.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ n : ℕ, P4758881125911697618.a (n + 1) =
      P4758881125911697618.a n + (P4758881125911697618.f1 (n + 1) : ℤ) := by
    intro n
    rw [ha_eq (n + 1), ha_eq n,
      Finset.sum_range_succ (fun j => P4758881125911697618.f1 j) (n + 1)]
    push_cast
    ring
  have hper : ∀ n : ℕ, P4758881125911697618.f1 (n + 3) = P4758881125911697618.f1 n := by
    intro n
    have hmod : (n + 3 + 1) % 3 = (n + 1) % 3 := by omega
    simp [P4758881125911697618.f1, hmod]
  have hb_rec : ∀ n : ℕ, 4 ≤ n →
      P2417433116165128359.a n = P2417433116165128359.a (n - 1) +
        P2417433116165128359.a (n - 3) - P2417433116165128359.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simp only [P2417433116165128359.a]
    rw [h]
    simp [h1, h2, h3]
  have hf0 : P4758881125911697618.f1 0 = 1 := by
    rw [hf]
    norm_num
  have hf1 : P4758881125911697618.f1 1 = 2 := by
    rw [hf]
    norm_num
  have hf2 : P4758881125911697618.f1 2 = 2 := by
    rw [hf]
    norm_num
  have hf3 : P4758881125911697618.f1 3 = 1 := by
    rw [hf]
    norm_num
  have ha0 : P4758881125911697618.a 0 = 0 := by
    rw [ha_eq 0]
    simp [hf0]
  have ha1 : P4758881125911697618.a 1 = 2 := by
    have h := ha_succ 0
    simpa [ha0, hf1] using h
  have ha2 : P4758881125911697618.a 2 = 4 := by
    have h := ha_succ 1
    simpa [ha1, hf2] using h
  have ha3 : P4758881125911697618.a 3 = 5 := by
    have h := ha_succ 2
    simpa [ha2, hf3] using h
  have hb0 : P2417433116165128359.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P2417433116165128359.a] using h
  have hb1 : P2417433116165128359.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P2417433116165128359.a] using h
  have hb2 : P2417433116165128359.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P2417433116165128359.a] using h
  have hb3 : P2417433116165128359.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P2417433116165128359.a] using h
  have main : ∀ n : ℕ, P4758881125911697618.a n = P2417433116165128359.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · push_neg at hn
        have ha_step : P4758881125911697618.a n =
            P4758881125911697618.a (n - 1) + (P4758881125911697618.f1 n : ℤ) := by
          have h := ha_succ (n - 1)
          rw [show n - 1 + 1 = n by omega] at h
          exact h
        have ha_step3 : P4758881125911697618.a (n - 3) =
            P4758881125911697618.a (n - 4) + (P4758881125911697618.f1 (n - 3) : ℤ) := by
          have h := ha_succ (n - 4)
          rw [show n - 4 + 1 = n - 3 by omega] at h
          exact h
        have hf_eq : P4758881125911697618.f1 n = P4758881125911697618.f1 (n - 3) := by
          have h := hper (n - 3)
          rw [show n - 3 + 3 = n by omega] at h
          exact h
        rw [ha_step, hb_rec n hn, ih (n - 1) (by omega),
          ← ih (n - 3) (by omega), ← ih (n - 4) (by omega), ha_step3, hf_eq]
        ring
  intro n
  rw [main n]
  simp [A047212]
