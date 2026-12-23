import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2, a(4)=2` -/
theorem A047392.P12030758183444533564.correct : A047392.P12030758183444533564.Spec := by
  have hf_step : ∀ n : ℕ, 5 ≤ n →
      P12030758183444533564.f1 n = P12030758183444533564.f1 (n - 4) := by
    intro n hn
    have hlt : n - 4 < n := by omega
    have hlen : ([0, 1, 2, 2, 2] : List ℕ).length ≤ n := hn
    unfold P12030758183444533564.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hfloor : ∀ m : ℕ, ⌊(3 * (m : ℚ)) / 4⌋ = ((3 * m / 4 : ℕ) : ℤ) := by
    intro m
    have h1 : (3 * m / 4) * 4 ≤ 3 * m := by omega
    have h2 : 3 * m < ((3 * m / 4) + 1) * 4 := by omega
    have h1q : ((3 * m / 4 : ℕ) : ℚ) ≤ (3 * (m : ℚ)) / 4 := by
      have h1c : (((3 * m / 4) * 4 : ℕ) : ℚ) ≤ (((3 * m : ℕ)) : ℚ) := by
        exact_mod_cast h1
      push_cast at h1c
      linarith
    have h2q : (3 * (m : ℚ)) / 4 < ((3 * m / 4 : ℕ) : ℚ) + 1 := by
      have h2c : (((3 * m : ℕ)) : ℚ) < ((((3 * m / 4) + 1) * 4 : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast at h2c
      linarith
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    exact ⟨h1q, h2q⟩
  have hBdef : ∀ m : ℕ,
      A047392.P7919398381241261674.a m =
        (m : ℤ) + ⌊(3 * (m : ℚ)) / 4⌋ := by
    intro m
    simp only [A047392.P7919398381241261674.a, SequenceMachineLib.memo_apply]
  have hB_step : ∀ n : ℕ, 5 ≤ n →
      A047392.P7919398381241261674.a n =
        A047392.P7919398381241261674.a (n - 1) +
        A047392.P7919398381241261674.a (n - 4) -
        A047392.P7919398381241261674.a (n - 5) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
    show A047392.P7919398381241261674.a (k + 5) =
      A047392.P7919398381241261674.a (k + 4) +
      A047392.P7919398381241261674.a (k + 1) -
      A047392.P7919398381241261674.a k
    have e5 : (3 * (k + 5) / 4 : ℕ) = (3 * (k + 1) / 4 : ℕ) + 3 := by omega
    have e4 : (3 * (k + 4) / 4 : ℕ) = (3 * k / 4 : ℕ) + 3 := by omega
    rw [hBdef (k + 5), hBdef (k + 4), hBdef (k + 1), hBdef k,
      hfloor (k + 5), hfloor (k + 4), hfloor (k + 1), hfloor k, e5, e4]
    push_cast
    ring
  have hsum_step : ∀ k : ℕ, 1 ≤ k →
      (P12030758183444533564.a k : ℤ) =
        (P12030758183444533564.a (k - 1) : ℤ) + (P12030758183444533564.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hnat : P12030758183444533564.a k =
        P12030758183444533564.a (k - 1) + P12030758183444533564.f1 k := by
      simp only [P12030758183444533564.a, SequenceMachineLib.memo_apply, hk1]
      rw [Finset.sum_range_succ]
    rw [hnat]
    simp only [Nat.cast_add]
  have key : ∀ n : ℕ, (P12030758183444533564.a n : ℤ) =
      A047392.P7919398381241261674.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [P12030758183444533564.a, P12030758183444533564.f1, A047392.P7919398381241261674.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt, Finset.sum_range_succ]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hs1 := hsum_step n (by omega)
        have hs4 := hsum_step (n - 4) (by omega)
        have e45 : n - 4 - 1 = n - 5 := by omega
        rw [e45] at hs4
        have hfc : (P12030758183444533564.f1 n : ℤ) =
            (P12030758183444533564.f1 (n - 4) : ℤ) := by
          rw [hf_step n hn5]
        linarith [hs1, hs4, hfc, ih1, ih4, ih5, hB_step n hn5]
  intro n
  rw [key n]
  simp [A047392]
