import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+4, 6), 1]` -/
theorem A047252.P15864265785762527559.correct : A047252.P15864265785762527559.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 6 ∣ l → SequenceMachineLib.valuation l 6 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 6 ∣ l →
      SequenceMachineLib.valuation l 6 = SequenceMachineLib.valuation (l / 6) 6 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hval : ∀ j : ℕ, SequenceMachineLib.valuation (j + 4) 6 < 1 ↔ ¬ 6 ∣ (j + 4) := by
    intro j
    constructor
    · intro hlt h6
      rw [hv_step _ (by omega) h6] at hlt
      omega
    · intro hnd
      rw [hv0 _ hnd]
      omega
  have hP : ∀ j : ℕ, (P15864265785762527559.f1 j < P15864265785762527559.f2 j) ↔ j % 6 ≠ 2 := by
    intro j
    have hf1 : P15864265785762527559.f1 j = SequenceMachineLib.valuation (j + 4) 6 := by
      simp [P15864265785762527559.f1]
    have hf2 : P15864265785762527559.f2 j = 1 := by
      simp [P15864265785762527559.f2]
    rw [hf1, hf2, hval j]
    omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P15864265785762527559.f1 j < P15864265785762527559.f2 j) m =
        m - (m + 3) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm : m % 6 ≠ 2 := (hP m).mp hif
        omega
      · have hm : m % 6 = 2 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hnth : ∀ k : ℕ,
      Nat.nth (fun j => P15864265785762527559.f1 j < P15864265785762527559.f2 j) k =
        k + (k + 3) / 5 := by
    intro k
    have hc_mod : (k + (k + 3) / 5) % 6 ≠ 2 := by omega
    have hcount_cand : Nat.count
        (fun j => P15864265785762527559.f1 j < P15864265785762527559.f2 j)
        (k + (k + 3) / 5) = k := by
      rw [hcountP]
      omega
    have hnth_count : Nat.nth
        (fun j => P15864265785762527559.f1 j < P15864265785762527559.f2 j)
        (Nat.count (fun j => P15864265785762527559.f1 j < P15864265785762527559.f2 j)
          (k + (k + 3) / 5)) = k + (k + 3) / 5 := by
      apply Nat.nth_count
      exact (hP _).mpr hc_mod
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have ha : ∀ k : ℕ, P15864265785762527559.a k = k + (k + 3) / 5 := by
    intro k
    simp only [P15864265785762527559.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth k
  have hb_step : ∀ k : ℕ, 6 ≤ k →
      A047252.P1494296195459283499.a k =
        A047252.P1494296195459283499.a (k - 1) +
        A047252.P1494296195459283499.a (k - 5) -
        A047252.P1494296195459283499.a (k - 6) := by
    intro k hk
    have hlen : ([0, 1, 3, 4, 5, 6] : List ℤ).length ≤ k := by
      show 6 ≤ k
      exact hk
    unfold A047252.P1494296195459283499.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show k - 1 < k by omega, show k - 5 < k by omega, show k - 6 < k by omega]
  have hbcand : ∀ k : ℕ,
      A047252.P1494296195459283499.a k = ((k + (k + 3) / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;>
          simp [A047252.P1494296195459283499.a, SequenceMachineLib.rec_of_lt]
      · have hk6 : 6 ≤ k := by omega
        rw [hb_step k hk6, ih (k - 1) (by omega), ih (k - 5) (by omega),
          ih (k - 6) (by omega)]
        omega
  have hA : A047252 (n + 1) =
      A047252.P1494296195459283499.a n := by
    unfold A047252
    simp
  rw [ha n, hA, hbcand n]
