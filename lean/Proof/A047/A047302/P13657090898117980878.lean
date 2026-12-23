import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=2` -/
theorem A047302.P13657090898117980878.correct : A047302.P13657090898117980878.Spec := by
  have hf0 : P13657090898117980878.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 0) (by decide)
    simpa [P13657090898117980878.f1] using h
  have hf1 : P13657090898117980878.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 1) (by decide)
    simpa [P13657090898117980878.f1] using h
  have hf2 : P13657090898117980878.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 2) (by decide)
    simpa [P13657090898117980878.f1] using h
  have hf3 : P13657090898117980878.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 3) (by decide)
    simpa [P13657090898117980878.f1] using h
  have hf4 : P13657090898117980878.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 4) (by decide)
    simpa [P13657090898117980878.f1] using h
  have hf5 : P13657090898117980878.f1 5 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 5) (by decide)
    simpa [P13657090898117980878.f1] using h
  have hf_rec : ∀ n, 6 ≤ n → P13657090898117980878.f1 n = P13657090898117980878.f1 (n - 5) ^ P13657090898117980878.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 1, 1, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := n) (by simpa using hn)
    have e1 : n - 5 < n := by omega
    have e2 : n - 2 < n := by omega
    simpa [P13657090898117980878.f1, e1, e2] using h
  have hb0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hb1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hlag : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hlen_num : ([1, 1, 1, 1, 2, 1] : List ℤ).length = 6 := rfl
    have hlen_den : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n (by rw [hlen_num]; exact hn) (by rw [hlen_den]; omega)
    rw [h]
    simp [hlen_den, Finset.sum_range_succ] <;> ring
  have hF : ∀ n, P13657090898117980878.f1 n = if n = 0 then 1 else if n % 5 = 0 ∨ n % 5 = 4 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3, hf4, hf5]
      · have hn6 : 6 ≤ n := by omega
        rw [hf_rec n hn6, IH (n - 5) (by omega), IH (n - 2) (by omega)]
        have e5 : (n - 5) % 5 = n % 5 := by omega
        have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
        rw [if_neg (show ¬(n - 5 = 0) by omega), if_neg (show ¬(n - 2 = 0) by omega), if_neg (show ¬(n = 0) by omega), e5, e2]
        generalize hr : n % 5 = r
        have hrlt : r < 5 := by rw [← hr]; exact Nat.mod_lt n (by norm_num)
        interval_cases r <;> norm_num
  have hB : ∀ n, 1 ≤ n → SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n - SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) = if n % 5 = 0 ∨ n % 5 = 4 then (2 : ℤ) else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn1
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
      · have hn6 : 6 ≤ n := by omega
        have hIH := IH (n - 5) (by omega) (by omega)
        have e1 : n - 5 - 1 = n - 6 := by omega
        rw [e1] at hIH
        have e5 : (n - 5) % 5 = n % 5 := by omega
        rw [e5] at hIH
        have hlag_n := hlag n hn6
        linarith
  have hall : ∀ n, ↑(∑ j ∈ Finset.range (n + 1), P13657090898117980878.f1 j) = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n with
    | zero => simp [hf0, hb0]
    | succ n ih =>
      have hf_eq : ↑(P13657090898117980878.f1 (n + 1)) = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n + 1) - SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
        have hfv := hF (n + 1)
        have hbd : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n + 1) - SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n = if (n + 1) % 5 = 0 ∨ (n + 1) % 5 = 4 then (2 : ℤ) else 1 := hB (n + 1) (by omega)
        simp [hfv, hbd]
      rw [Finset.sum_range_succ]
      push_cast
      push_cast at ih
      rw [ih, hf_eq]
      ring
  intro n
  have ha : P13657090898117980878.a n = ∑ j ∈ Finset.range (n + 1), P13657090898117980878.f1 j := rfl
  have hA : A047302 (n + 1) = SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := rfl
  rw [hA, ha]
  exact hall n
