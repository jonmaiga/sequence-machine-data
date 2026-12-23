import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1` -/
theorem A047203.P6824517010907581077.correct : A047203.P6824517010907581077.Spec := by
  have hf0 : P6824517010907581077.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 1] : List ℕ)
      (fun n f => Nat.factorial (f (n - 4))) 0 (by decide)
    simpa [P6824517010907581077.f1] using h
  have hf1 : P6824517010907581077.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 1] : List ℕ)
      (fun n f => Nat.factorial (f (n - 4))) 1 (by decide)
    simpa [P6824517010907581077.f1] using h
  have hf2 : P6824517010907581077.f1 2 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 1] : List ℕ)
      (fun n f => Nat.factorial (f (n - 4))) 2 (by decide)
    simpa [P6824517010907581077.f1] using h
  have hf3 : P6824517010907581077.f1 3 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2, 1, 1] : List ℕ)
      (fun n f => Nat.factorial (f (n - 4))) 3 (by decide)
    simpa [P6824517010907581077.f1] using h
  have hb0 : P9378854928714187791.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [P9378854928714187791.a] using h
  have hb1 : P9378854928714187791.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [P9378854928714187791.a] using h
  have hb2 : P9378854928714187791.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [P9378854928714187791.a] using h
  have hb3 : P9378854928714187791.a 3 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [P9378854928714187791.a] using h
  have hb4 : P9378854928714187791.a 4 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [P9378854928714187791.a] using h
  have hf_rec : ∀ k : ℕ, 4 ≤ k → P6824517010907581077.f1 k =
      Nat.factorial (P6824517010907581077.f1 (k - 4)) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([0, 2, 1, 1] : List ℕ)
      (fun n f => Nat.factorial (f (n - 4))) k (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P6824517010907581077.f1, hlt] using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k → P9378854928714187791.a k =
      P9378854928714187791.a (k - 1) + P9378854928714187791.a (k - 4) -
      P9378854928714187791.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 4 < k := by omega
    have h3 : k - 5 < k := by omega
    simpa [P9378854928714187791.a, h1, h2, h3] using h
  have hf_val : ∀ k : ℕ, 1 ≤ k → P6824517010907581077.f1 k = 1 ∨
      P6824517010907581077.f1 k = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk4 : k < 4
      · have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · simp [hf1]
        · simp [hf2]
        · simp [hf3]
      · have hk4le : 4 ≤ k := by omega
        rw [hf_rec k hk4le]
        by_cases h0 : k - 4 = 0
        · simp [h0, hf0]
        · have ih' := ih (k - 4) (by omega) (by omega)
          rcases ih' with h | h <;> rw [h] <;> decide
  have hf_period : ∀ k : ℕ, 1 ≤ k →
      P6824517010907581077.f1 (k + 4) = P6824517010907581077.f1 k := by
    intro k hk
    have h := hf_rec (k + 4) (by omega)
    have e : k + 4 - 4 = k := by omega
    rw [e] at h
    rw [h]
    rcases hf_val k hk with hv | hv <;> rw [hv] <;> decide
  have hf4 : P6824517010907581077.f1 4 = 1 := by
    have h := hf_rec 4 (by norm_num)
    simpa [hf0] using h
  have hs0 : (∑ j ∈ Finset.range 1, P6824517010907581077.f1 j) = 0 := by
    have h := Finset.sum_range_succ (fun j => P6824517010907581077.f1 j) 0
    simpa [hf0] using h
  have hs1 : (∑ j ∈ Finset.range 2, P6824517010907581077.f1 j) = 2 := by
    have h := Finset.sum_range_succ (fun j => P6824517010907581077.f1 j) 1
    rw [hs0, hf1] at h
    exact h
  have hs2 : (∑ j ∈ Finset.range 3, P6824517010907581077.f1 j) = 3 := by
    have h := Finset.sum_range_succ (fun j => P6824517010907581077.f1 j) 2
    rw [hs1, hf2] at h
    exact h
  have hs3 : (∑ j ∈ Finset.range 4, P6824517010907581077.f1 j) = 4 := by
    have h := Finset.sum_range_succ (fun j => P6824517010907581077.f1 j) 3
    rw [hs2, hf3] at h
    exact h
  have hs4 : (∑ j ∈ Finset.range 5, P6824517010907581077.f1 j) = 5 := by
    have h := Finset.sum_range_succ (fun j => P6824517010907581077.f1 j) 4
    rw [hs3, hf4] at h
    exact h
  have hmain : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1),
      P6824517010907581077.f1 j) : ℤ) = P9378854928714187791.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · rw [hb0]
          exact_mod_cast hs0
        · rw [hb1]
          exact_mod_cast hs1
        · rw [hb2]
          exact_mod_cast hs2
        · rw [hb3]
          exact_mod_cast hs3
        · rw [hb4]
          exact_mod_cast hs4
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have e1 : n - 1 + 1 = n := by omega
        rw [e1] at ih1
        have e5 : n - 5 + 1 = n - 4 := by omega
        rw [e5] at ih5
        have hper : P6824517010907581077.f1 n =
            P6824517010907581077.f1 (n - 4) := by
          have h := hf_period (n - 4) (by omega)
          have e : n - 4 + 4 = n := by omega
          rwa [e] at h
        have hsum_d : (∑ j ∈ Finset.range (n - 4 + 1),
            P6824517010907581077.f1 j) =
            (∑ j ∈ Finset.range (n - 4), P6824517010907581077.f1 j) +
            P6824517010907581077.f1 (n - 4) :=
          Finset.sum_range_succ _ _
        have hdiff : (P6824517010907581077.f1 (n - 4) : ℤ) =
            P9378854928714187791.a (n - 4) -
            P9378854928714187791.a (n - 5) := by
          have hc : ((∑ j ∈ Finset.range (n - 4 + 1),
                P6824517010907581077.f1 j) : ℤ) =
              ((∑ j ∈ Finset.range (n - 4),
                P6824517010907581077.f1 j) : ℤ) +
              (P6824517010907581077.f1 (n - 4) : ℤ) := by
            exact_mod_cast hsum_d
          rw [ih4, ih5] at hc
          linarith
        have hsum_n : (∑ j ∈ Finset.range (n + 1),
            P6824517010907581077.f1 j) =
            (∑ j ∈ Finset.range n, P6824517010907581077.f1 j) +
            P6824517010907581077.f1 n :=
          Finset.sum_range_succ _ _
        have hcast_n : ((∑ j ∈ Finset.range (n + 1),
              P6824517010907581077.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range n, P6824517010907581077.f1 j) : ℤ) +
            (P6824517010907581077.f1 n : ℤ) := by
          exact_mod_cast hsum_n
        rw [hcast_n, ih1, hper, hdiff, hb_rec n hn5]
        ring
  intro n
  have ha_eq : (P6824517010907581077.a n : ℤ) =
      ((∑ j ∈ Finset.range (n + 1), P6824517010907581077.f1 j) : ℤ) := by
    simp only [P6824517010907581077.a, SequenceMachineLib.memo_apply, Nat.cast_sum]
  have hb_eq : A047203 (n + 1) = P9378854928714187791.a n := by
    simp [A047203]
  rw [ha_eq, hb_eq]
  exact hmain n
