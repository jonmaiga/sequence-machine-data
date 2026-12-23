import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=2` -/
theorem A047379.P13230014267247684559.correct : A047379.P13230014267247684559.Spec := by
  have hf_step : ∀ n : ℕ, 5 ≤ n →
        P13230014267247684559.f1 n = P13230014267247684559.f1 (n - 4) := by
    intro n hn
    have hlt : n - 4 < n := by omega
    have hlen : ([0, 2, 2, 1, 2] : List ℕ).length ≤ n := hn
    unfold P13230014267247684559.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hf_period : ∀ k : ℕ, 1 ≤ k →
      P13230014267247684559.f1 (k + 4) = P13230014267247684559.f1 k := by
    intro k hk
    have h := hf_step (k + 4) (by omega)
    have e : k + 4 - 4 = k := by omega
    rw [e] at h
    exact h
  have hf_sum : ∀ t : ℕ,
      P13230014267247684559.f1 (1 + t) + P13230014267247684559.f1 (2 + t) +
        P13230014267247684559.f1 (3 + t) + P13230014267247684559.f1 (4 + t) = 7 := by
    intro t
    induction t with
    | zero =>
      norm_num [P13230014267247684559.f1, SequenceMachineLib.rec_of_lt]
    | succ t ih =>
      have hper := hf_period (1 + t) (by omega)
      have e1 : 1 + (t + 1) = 2 + t := by omega
      have e2 : 2 + (t + 1) = 3 + t := by omega
      have e3 : 3 + (t + 1) = 4 + t := by omega
      have e4 : 4 + (t + 1) = 1 + t + 4 := by omega
      rw [e1, e2, e3, e4, hper]
      omega
  have hsum_step : ∀ k : ℕ, 1 ≤ k →
      (P13230014267247684559.a k : ℤ) =
        (P13230014267247684559.a (k - 1) : ℤ) + (P13230014267247684559.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hnat : P13230014267247684559.a k =
        P13230014267247684559.a (k - 1) + P13230014267247684559.f1 k := by
      simp only [P13230014267247684559.a, SequenceMachineLib.memo_apply, hk1]
      rw [Finset.sum_range_succ]
    rw [hnat]
    simp only [Nat.cast_add]
  have ha4 : ∀ n : ℕ, 4 ≤ n →
      (P13230014267247684559.a n : ℤ) = (P13230014267247684559.a (n - 4) : ℤ) + 7 := by
    intro n hn
    have s1 := hsum_step n (by omega)
    have s2 := hsum_step (n - 1) (by omega)
    have s3 := hsum_step (n - 2) (by omega)
    have s4 := hsum_step (n - 3) (by omega)
    have e1 : n - 1 - 1 = n - 2 := by omega
    rw [e1] at s2
    have e2 : n - 2 - 1 = n - 3 := by omega
    rw [e2] at s3
    have e3 : n - 3 - 1 = n - 4 := by omega
    rw [e3] at s4
    have hsum := hf_sum (n - 4)
    have fe1 : 1 + (n - 4) = n - 3 := by omega
    have fe2 : 2 + (n - 4) = n - 2 := by omega
    have fe3 : 3 + (n - 4) = n - 1 := by omega
    have fe4 : 4 + (n - 4) = n := by omega
    rw [fe1, fe2, fe3, fe4] at hsum
    have hsumZ : (P13230014267247684559.f1 (n - 3) : ℤ) +
        (P13230014267247684559.f1 (n - 2) : ℤ) +
        (P13230014267247684559.f1 (n - 1) : ℤ) +
        (P13230014267247684559.f1 n : ℤ) = 7 := by
      exact_mod_cast hsum
    linarith [s1, s2, s3, s4, hsumZ]
  have hfloor7 : ∀ x : ℚ, ⌊x + 7⌋ = ⌊x⌋ + 7 := by
    intro x
    rw [Int.floor_eq_iff]
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hB4 : ∀ m : ℕ,
      A047379.P17549480005259058231.a (m + 4) =
        A047379.P17549480005259058231.a m + 7 := by
    intro m
    simp only [A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply]
    rw [← hfloor7]
    congr 1
    push_cast
    ring
  have hB0 : A047379.P17549480005259058231.a 0 = 0 := by
    norm_num [A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, Int.floor_eq_iff]
  have hB1 : A047379.P17549480005259058231.a 1 = 2 := by
    norm_num [A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, Int.floor_eq_iff]
  have hB2 : A047379.P17549480005259058231.a 2 = 4 := by
    norm_num [A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, Int.floor_eq_iff]
  have hB3 : A047379.P17549480005259058231.a 3 = 5 := by
    norm_num [A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, Int.floor_eq_iff]
  have key : ∀ n : ℕ, (P13230014267247684559.a n : ℤ) =
      A047379.P17549480005259058231.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [P13230014267247684559.a, P13230014267247684559.f1,
          SequenceMachineLib.rec_of_lt, Finset.sum_range_succ, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        have ih4 := ih (n - 4) (by omega)
        have ha := ha4 n hn4
        have hb : A047379.P17549480005259058231.a n =
            A047379.P17549480005259058231.a (n - 4) + 7 := by
          have h := hB4 (n - 4)
          have e : n - 4 + 4 = n := by omega
          rw [e] at h
          exact h
        linarith [ha, ih4, hb]
  intro n
  rw [key n]
  simp [A047379]
