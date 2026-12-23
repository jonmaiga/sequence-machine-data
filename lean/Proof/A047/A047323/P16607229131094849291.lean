import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3/gcd(a(n-1), ∑[n])]` with `a(0)=2` -/
theorem A047323.P16607229131094849291.correct : A047323.P16607229131094849291.Spec := by
  have hf2 : ∀ j, P16607229131094849291.f2 j = j := by
    intro j
    simp [P16607229131094849291.f2]
  have hround_nat : ∀ m : ℕ, SequenceMachineLib.roundAway ((m : ℚ)) = (m : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by exact_mod_cast Nat.zero_le m), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf0 : P16607229131094849291.f1 0 = 2 := by
    have hlt : (0 : ℕ) < ([2] : List ℚ).length := by simp
    simp only [P16607229131094849291.f1]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hSmod : ∀ n, (∑ j ∈ Finset.range (n + 1), P16607229131094849291.f2 j) % 3 =
      if n % 3 = 1 then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      simp [hf2]
    | succ n ih =>
      have hsum : (∑ j ∈ Finset.range (n + 1 + 1), P16607229131094849291.f2 j) =
          (∑ j ∈ Finset.range (n + 1), P16607229131094849291.f2 j) + (n + 1) := by
        simp [Finset.sum_range_succ, hf2]
      rw [hsum]
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hcases with h | h | h
      · have hSn : (∑ j ∈ Finset.range (n + 1), P16607229131094849291.f2 j) % 3 = 0 := by
          simpa [h] using ih
        have ht : (n + 1) % 3 = 1 := by omega
        rw [if_pos ht]
        omega
      · have hSn : (∑ j ∈ Finset.range (n + 1), P16607229131094849291.f2 j) % 3 = 1 := by
          simpa [h] using ih
        have ht : ¬ (n + 1) % 3 = 1 := by omega
        rw [if_neg ht]
        omega
      · have hSn : (∑ j ∈ Finset.range (n + 1), P16607229131094849291.f2 j) % 3 = 0 := by
          simpa [h] using ih
        have ht : ¬ (n + 1) % 3 = 1 := by omega
        rw [if_neg ht]
        omega
  have hdvd3 : ∀ n, 3 ∣ (∑ j ∈ Finset.range (n + 1), P16607229131094849291.f2 j) ↔ n % 3 ≠ 1 := by
    intro n
    rw [Nat.dvd_iff_mod_eq_zero, hSmod n]
    by_cases hc : n % 3 = 1 <;> simp [hc]
  have hgcd3_nat : ∀ m : ℕ, Nat.gcd 3 m = if 3 ∣ m then 3 else 1 := by
    intro m
    by_cases hm : 3 ∣ m
    · rw [if_pos hm]
      exact dvd_antisymm (Nat.gcd_dvd_left 3 m) (Nat.dvd_gcd dvd_rfl hm)
    · rw [if_neg hm]
      have hdvdle := Nat.gcd_dvd_left 3 m
      have hle : Nat.gcd 3 m ≤ 3 := Nat.le_of_dvd (by norm_num) hdvdle
      have hpos : 0 < Nat.gcd 3 m := Nat.gcd_pos_of_pos_left m (by norm_num)
      have hne3 : Nat.gcd 3 m ≠ 3 := by
        intro hgg
        apply hm
        rw [← hgg]
        exact Nat.gcd_dvd_right 3 m
      have hcases : Nat.gcd 3 m = 1 ∨ Nat.gcd 3 m = 2 ∨ Nat.gcd 3 m = 3 := by omega
      rcases hcases with h | h | h
      · exact h
      · exfalso
        rw [h] at hdvdle
        norm_num at hdvdle
      · exact absurd h hne3
  have hgcd3 : ∀ m : ℕ, Int.gcd 3 ((m : ℤ)) = if 3 ∣ m then 3 else 1 := by
    intro m
    simpa [Int.gcd] using hgcd3_nat m
  have hf_succ : ∀ k, P16607229131094849291.f1 (k + 1) =
      3 / (Int.gcd (SequenceMachineLib.roundAway (P16607229131094849291.f1 k))
        ((∑ j ∈ Finset.range (k + 1 + 1), P16607229131094849291.f2 j : ℕ) : ℤ) : ℚ) := by
    intro k
    have hle : ([2] : List ℚ).length ≤ k + 1 := by simp
    simp only [P16607229131094849291.f1]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp
  have hS1 : (∑ j ∈ Finset.range (0 + 1 + 1), P16607229131094849291.f2 j) = 1 := by
    simp [hf2, Finset.sum_range_succ]
  have keyF : ∀ k, P16607229131094849291.f1 (k + 1) =
      if (k + 1) % 3 = 2 then (1 : ℚ) else 3 := by
    intro k
    induction k with
    | zero =>
      have hr0 : SequenceMachineLib.roundAway (P16607229131094849291.f1 0) = 2 := by
        rw [hf0]
        simpa using hround_nat 2
      have hgcd0 : Int.gcd (SequenceMachineLib.roundAway (P16607229131094849291.f1 0))
          ((∑ j ∈ Finset.range (0 + 1 + 1), P16607229131094849291.f2 j : ℕ) : ℤ) = 1 := by
        rw [hr0, hS1]
        simp [Int.gcd]
      rw [hf_succ 0, hgcd0]
      norm_num
    | succ k ih =>
      have hmodcases : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
      rcases hmodcases with h | h | h
      · have hprev : P16607229131094849291.f1 (k + 1) = 3 := by
          simpa [h] using ih
        have htarget : (k + 1 + 1) % 3 = 1 := by omega
        have hiff := hdvd3 (k + 1 + 1)
        rw [htarget] at hiff
        have hndvd : ¬ 3 ∣ (∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j) := by
          simpa using hiff
        have hgcd : Int.gcd (SequenceMachineLib.roundAway (P16607229131094849291.f1 (k + 1)))
            ((∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j : ℕ) : ℤ) = 1 := by
          rw [hprev]
          have hr3 : SequenceMachineLib.roundAway (3 : ℚ) = 3 := by
            simpa using hround_nat 3
          rw [hr3]
          have hg := hgcd3 (∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j)
          rw [if_neg hndvd] at hg
          exact hg
        rw [hf_succ (k + 1), hgcd, if_neg (by omega : ¬ (k + 1 + 1) % 3 = 2)]
        norm_num
      · have hprev : P16607229131094849291.f1 (k + 1) = 3 := by
          simpa [h] using ih
        have htarget : (k + 1 + 1) % 3 = 2 := by omega
        have hdvd' : 3 ∣ (∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j) :=
          (hdvd3 (k + 1 + 1)).mpr (by omega)
        have hgcd : Int.gcd (SequenceMachineLib.roundAway (P16607229131094849291.f1 (k + 1)))
            ((∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j : ℕ) : ℤ) = 3 := by
          rw [hprev]
          have hr3 : SequenceMachineLib.roundAway (3 : ℚ) = 3 := by
            simpa using hround_nat 3
          rw [hr3]
          have hg := hgcd3 (∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j)
          rw [if_pos hdvd'] at hg
          exact hg
        rw [hf_succ (k + 1), hgcd, if_pos htarget]
        norm_num
      · have hprev : P16607229131094849291.f1 (k + 1) = 1 := by
          simpa [h] using ih
        have htarget : (k + 1 + 1) % 3 = 0 := by omega
        have hgcd : Int.gcd (SequenceMachineLib.roundAway (P16607229131094849291.f1 (k + 1)))
            ((∑ j ∈ Finset.range (k + 1 + 1 + 1), P16607229131094849291.f2 j : ℕ) : ℤ) = 1 := by
          rw [hprev]
          have hr1 : SequenceMachineLib.roundAway (1 : ℚ) = 1 := by
            simpa using hround_nat 1
          rw [hr1]
          simp [Int.gcd]
        rw [hf_succ (k + 1), hgcd, if_neg (by omega : ¬ (k + 1 + 1) % 3 = 2)]
        norm_num
  have hb0 : P3537083881865610159.a 0 = 2 := by
    have hlt : (0 : ℕ) < ([2, 5, 6, 9] : List ℤ).length := by simp
    simp only [P3537083881865610159.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb1 : P3537083881865610159.a 1 = 5 := by
    have hlt : (1 : ℕ) < ([2, 5, 6, 9] : List ℤ).length := by simp
    simp only [P3537083881865610159.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb2 : P3537083881865610159.a 2 = 6 := by
    have hlt : (2 : ℕ) < ([2, 5, 6, 9] : List ℤ).length := by simp
    simp only [P3537083881865610159.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb3 : P3537083881865610159.a 3 = 9 := by
    have hlt : (3 : ℕ) < ([2, 5, 6, 9] : List ℤ).length := by simp
    simp only [P3537083881865610159.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb_rec : ∀ n, 4 ≤ n → P3537083881865610159.a n =
      P3537083881865610159.a (n - 1) + P3537083881865610159.a (n - 3) - P3537083881865610159.a (n - 4) := by
    intro n hn
    have hle : ([2, 5, 6, 9] : List ℤ).length ≤ n := by simpa using hn
    simp only [P3537083881865610159.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hb_diff : ∀ n, 1 ≤ n → P3537083881865610159.a n - P3537083881865610159.a (n - 1) =
      if n % 3 = 2 then (1 : ℤ) else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | hn4
      · norm_num [hb0, hb1]
      · norm_num [hb1, hb2]
      · norm_num [hb2, hb3]
      · have hrec := hb_rec n hn4
        have hdiff_eq : P3537083881865610159.a n - P3537083881865610159.a (n - 1) =
            P3537083881865610159.a (n - 3) - P3537083881865610159.a (n - 4) := by
          omega
        have hih := ih (n - 3) (by omega) (by omega)
        have hsub : n - 3 - 1 = n - 4 := by omega
        rw [hsub] at hih
        have hmod : (n - 3) % 3 = n % 3 := by omega
        rw [hmod] at hih
        rw [hdiff_eq, hih]
  have ha0 : P16607229131094849291.a 0 = 2 := by
    simp only [P16607229131094849291.a, SequenceMachineLib.memo_apply]
    simp [hf0]
  have hstep_a : ∀ k, P16607229131094849291.a (k + 1) =
      P16607229131094849291.a k + P16607229131094849291.f1 (k + 1) := by
    intro k
    simp only [P16607229131094849291.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have main : ∀ n, P16607229131094849291.a n = (P3537083881865610159.a n : ℚ) := by
    intro n
    induction n with
    | zero =>
      rw [ha0, hb0]
      norm_num
    | succ k ih =>
      have hdiffQ : (P3537083881865610159.a (k + 1) : ℚ) =
          (P3537083881865610159.a k : ℚ) + P16607229131094849291.f1 (k + 1) := by
        have hbd := hb_diff (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hbd
        have hfk := keyF k
        by_cases hc : (k + 1) % 3 = 2
        · rw [if_pos hc] at hbd
          rw [if_pos hc] at hfk
          rw [hfk]
          have hcast : ((P3537083881865610159.a (k + 1) - P3537083881865610159.a k : ℤ) : ℚ) = 1 := by
            exact_mod_cast hbd
          push_cast at hcast
          linarith
        · rw [if_neg hc] at hbd
          rw [if_neg hc] at hfk
          rw [hfk]
          have hcast : ((P3537083881865610159.a (k + 1) - P3537083881865610159.a k : ℤ) : ℚ) = 3 := by
            exact_mod_cast hbd
          push_cast at hcast
          linarith
      rw [hstep_a k, ih, hdiffQ]
  intro n
  rw [main n]
  simp [A047323]
