import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047274(n+1)]` -/
theorem A047305.P5384441501473922798.correct : A047305.P5384441501473922798.Spec := by
  intro n
  classical
  have hB0 : A047274.P7752692210425031981.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := 0) (by simp)
    simpa [A047274.P7752692210425031981.a] using h
  have hstep : ∀ n : ℕ, 1 ≤ n →
      A047274.P7752692210425031981.a n =
        7 * ((n : ℤ) + 1) - A047274.P7752692210425031981.a (n - 1) - 13 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := n) (by simpa using hn)
    simpa [A047274.P7752692210425031981.a, hlt] using h
  have hpair : ∀ k : ℕ,
      A047274.P7752692210425031981.a (2 * k) = 7 * (k : ℤ) ∧
        A047274.P7752692210425031981.a (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h := hstep 1 (by norm_num)
        simpa [hB0] using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hEven : A047274.P7752692210425031981.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) := by
        have h := hstep (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih2] at h
        have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, h]
        push_cast
        ring
      have hOdd : A047274.P7752692210425031981.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hstep (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega] at h
        have hEven' : A047274.P7752692210425031981.a (2 * k + 2) =
            7 * ((k + 1 : ℕ) : ℤ) := by
          have e : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [← e]
          exact hEven
        rw [hEven'] at h
        have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e2, h]
        push_cast
        ring
      exact ⟨hEven, hOdd⟩
  have hf1B : ∀ j : ℕ, A047305.P5384441501473922798.f1 j =
      A047274.P7752692210425031981.a j := by
    intro j
    simp [A047305.P5384441501473922798.f1, A047274,
      SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ,
      (∀ j, A047305.P5384441501473922798.f1 j ≠ (x : ℤ)) ↔
        x % 7 ≠ 0 ∧ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1B, (hpair (x / 7)).1]
        have hxZ : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) := by
          have hxn : x = 7 * (x / 7) := by omega
          exact_mod_cast hxn
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1B, (hpair (x / 7)).2]
        have hxZ : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 1 := by
          have hxn : x = 7 * (x / 7) + 1 := by omega
          exact_mod_cast hxn
        omega
    · intro hx j hj
      rw [hf1B] at hj
      have hc : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hc with hc | hc
      · rw [hc, (hpair (j / 2)).1] at hj
        apply hx.1
        omega
      · rw [hc, (hpair (j / 2)).2] at hj
        apply hx.2
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047305.P5384441501473922798.f1 j ≠ (x : ℤ)) m +
        ((m + 6) / 7 + (m + 5) / 7) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ]
      by_cases h0 : m % 7 = 0
      · have hpm : ¬ ∀ j, A047305.P5384441501473922798.f1 j ≠ (m : ℤ) :=
          fun hp => ((hp_iff m).mp hp).1 h0
        rw [if_neg hpm]
        have e1 : (m + 1 + 6) / 7 = (m + 6) / 7 + 1 := by omega
        have e2 : (m + 5) / 7 = (m + 6) / 7 := by omega
        omega
      · by_cases h1 : m % 7 = 1
        · have hpm : ¬ ∀ j, A047305.P5384441501473922798.f1 j ≠ (m : ℤ) :=
            fun hp => ((hp_iff m).mp hp).2 h1
          rw [if_neg hpm]
          have e1 : (m + 1 + 6) / 7 = (m + 6) / 7 := by omega
          have e2 : (m + 1 + 5) / 7 = (m + 5) / 7 + 1 := by omega
          omega
        · have hpm : ∀ j, A047305.P5384441501473922798.f1 j ≠ (m : ℤ) :=
            (hp_iff m).mpr ⟨h0, h1⟩
          rw [if_pos hpm]
          have e1 : (m + 1 + 6) / 7 = (m + 5) / 7 := by omega
          omega
  have hrec : ∀ k : ℕ, 6 ≤ k →
      A047305.P12762120673703858608.a k =
        A047305.P12762120673703858608.a (k - 1) +
        A047305.P12762120673703858608.a (k - 5) -
        A047305.P12762120673703858608.a (k - 6) := by
    intro k hk
    have hn6 : ([2, 1, 1, 1, 1, 1] : List ℤ).length ≤ k := by
      show 6 ≤ k
      omega
    have hd : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ k + 1 := by
      show 7 ≤ k + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k hn6 hd
    simp only [A047305.P12762120673703858608.a, SequenceMachineLib.memo_apply]
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hO0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hO1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
    rw [hO0]
    decide
  have hO2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
    rw [hO0, hO1]
    decide
  have hO3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
    rw [hO0, hO1, hO2]
    decide
  have hO4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
    rw [hO0, hO1, hO2, hO3]
    decide
  have hO5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
    rw [hO0, hO1, hO2, hO3, hO4]
    decide
  have hC : ∀ k : ℕ, A047305.P12762120673703858608.a k =
      ((7 * (k / 5) + k % 5 + 2 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;>
          simp only [A047305.P12762120673703858608.a,
            SequenceMachineLib.memo_apply, hO0, hO1, hO2, hO3, hO4, hO5] <;>
          norm_num
      · have hk6 : 6 ≤ k := by omega
        rw [hrec k hk6, ih (k - 1) (by omega), ih (k - 5) (by omega),
          ih (k - 6) (by omega)]
        have hr5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
        rcases hr5 with hr | hr | hr | hr | hr <;> omega
  have hpT : ∀ j, A047305.P5384441501473922798.f1 j ≠
      ((7 * (n / 5) + n % 5 + 2 : ℕ) : ℤ) :=
    (hp_iff (7 * (n / 5) + n % 5 + 2)).mpr ⟨by omega, by omega⟩
  have hcountT : Nat.count
      (fun x => ∀ j, A047305.P5384441501473922798.f1 j ≠ (x : ℤ))
      (7 * (n / 5) + n % 5 + 2) = n := by
    have h := hcount (7 * (n / 5) + n % 5 + 2)
    have e1 : (7 * (n / 5) + n % 5 + 2 + 6) / 7 = n / 5 + 1 := by omega
    have e2 : (7 * (n / 5) + n % 5 + 2 + 5) / 7 = n / 5 + 1 := by omega
    omega
  have hnth : Nat.nth
      (fun x => ∀ j, A047305.P5384441501473922798.f1 j ≠ (x : ℤ)) n =
      7 * (n / 5) + n % 5 + 2 := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, A047305.P5384441501473922798.f1 j ≠ (x : ℤ)) hpT
    rw [hcountT] at h
    exact h
  have ha : A047305.P5384441501473922798.a n =
      7 * (n / 5) + n % 5 + 2 := by
    simp only [A047305.P5384441501473922798.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  simp only [A047305, Nat.add_sub_cancel]
  rw [hC n]
