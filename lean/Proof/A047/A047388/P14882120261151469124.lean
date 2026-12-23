import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=2` -/
theorem A047388.P14882120261151469124.correct : A047388.P14882120261151469124.Spec := by
  have hf0 : P14882120261151469124.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 3, 2] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P14882120261151469124.f1] using h
  have hf1 : P14882120261151469124.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 3, 2] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P14882120261151469124.f1] using h
  have hf2 : P14882120261151469124.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 3, 2] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P14882120261151469124.f1] using h
  have hf3 : P14882120261151469124.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 3, 2] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by norm_num)
    simpa [P14882120261151469124.f1] using h
  have hf4 : P14882120261151469124.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 3, 2] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by norm_num)
    simpa [P14882120261151469124.f1] using h
  have hb0 : A047388.P13589031924745103338.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by norm_num)
    simpa [A047388.P13589031924745103338.a] using h
  have hb1 : A047388.P13589031924745103338.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by norm_num)
    simpa [A047388.P13589031924745103338.a] using h
  have hb2 : A047388.P13589031924745103338.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by norm_num)
    simpa [A047388.P13589031924745103338.a] using h
  have hb3 : A047388.P13589031924745103338.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by norm_num)
    simpa [A047388.P13589031924745103338.a] using h
  have hb4 : A047388.P13589031924745103338.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by norm_num)
    simpa [A047388.P13589031924745103338.a] using h
  have ha0 : P14882120261151469124.a 0 = 0 := by
    norm_num [P14882120261151469124.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha1 : P14882120261151469124.a 1 = 1 := by
    norm_num [P14882120261151469124.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha2 : P14882120261151469124.a 2 = 2 := by
    norm_num [P14882120261151469124.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha3 : P14882120261151469124.a 3 = 5 := by
    norm_num [P14882120261151469124.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha4 : P14882120261151469124.a 4 = 7 := by
    norm_num [P14882120261151469124.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hf_step : ∀ n : ℕ, 5 ≤ n → P14882120261151469124.f1 n = P14882120261151469124.f1 (n - 4) ^ P14882120261151469124.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 3, 2] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := n) (by simpa using hn)
    have h1 : n - 4 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P14882120261151469124.f1, h1, h2] using h
  have hb_step : ∀ n : ℕ, 5 ≤ n → A047388.P13589031924745103338.a n = A047388.P13589031924745103338.a (n - 1) + A047388.P13589031924745103338.a (n - 4) - A047388.P13589031924745103338.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simpa [A047388.P13589031924745103338.a, h1, h2, h3] using h
  have hblock : ∀ t : ℕ, P14882120261151469124.f1 (4 * t + 1) = 1 ∧ P14882120261151469124.f1 (4 * t + 2) = 1 ∧ P14882120261151469124.f1 (4 * t + 3) = 3 ∧ P14882120261151469124.f1 (4 * t + 4) = 2 := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hf1, hf2, hf3, hf4]
    | succ t ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have e5 : P14882120261151469124.f1 (4 * (t + 1) + 1) = 1 := by
        have hs := hf_step (4 * (t + 1) + 1) (by omega)
        rw [show 4 * (t + 1) + 1 - 4 = 4 * t + 1 by omega, show 4 * (t + 1) + 1 - 2 = 4 * t + 3 by omega, h1, h3] at hs
        norm_num at hs
        exact hs
      have e6 : P14882120261151469124.f1 (4 * (t + 1) + 2) = 1 := by
        have hs := hf_step (4 * (t + 1) + 2) (by omega)
        rw [show 4 * (t + 1) + 2 - 4 = 4 * t + 2 by omega, show 4 * (t + 1) + 2 - 2 = 4 * t + 4 by omega, h2, h4] at hs
        norm_num at hs
        exact hs
      have e7 : P14882120261151469124.f1 (4 * (t + 1) + 3) = 3 := by
        have hs := hf_step (4 * (t + 1) + 3) (by omega)
        rw [show 4 * (t + 1) + 3 - 4 = 4 * t + 3 by omega, show 4 * (t + 1) + 3 - 2 = 4 * (t + 1) + 1 by omega, h3, e5] at hs
        norm_num at hs
        exact hs
      have e8 : P14882120261151469124.f1 (4 * (t + 1) + 4) = 2 := by
        have hs := hf_step (4 * (t + 1) + 4) (by omega)
        rw [show 4 * (t + 1) + 4 - 4 = 4 * t + 4 by omega, show 4 * (t + 1) + 4 - 2 = 4 * (t + 1) + 2 by omega, h4, e6] at hs
        norm_num at hs
        exact hs
      exact ⟨e5, e6, e7, e8⟩
  have hper : ∀ k : ℕ, 1 ≤ k → P14882120261151469124.f1 (k + 4) = P14882120261151469124.f1 k := by
    intro k hk
    obtain ⟨t, ht⟩ : ∃ t : ℕ, k = 4 * t + 1 ∨ k = 4 * t + 2 ∨ k = 4 * t + 3 ∨ k = 4 * t + 4 := by
      refine ⟨(k - 1) / 4, ?_⟩
      have hmod : (k - 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hdiv : 4 * ((k - 1) / 4) + (k - 1) % 4 = k - 1 := by
        have h := Nat.div_add_mod (k - 1) 4
        omega
      omega
    rcases ht with rfl | rfl | rfl | rfl
    · have h1 := (hblock t).1
      have h2 := (hblock (t + 1)).1
      rw [show 4 * t + 1 + 4 = 4 * (t + 1) + 1 by ring, h2, h1]
    · have h1 := (hblock t).2.1
      have h2 := (hblock (t + 1)).2.1
      rw [show 4 * t + 2 + 4 = 4 * (t + 1) + 2 by ring, h2, h1]
    · have h1 := (hblock t).2.2.1
      have h2 := (hblock (t + 1)).2.2.1
      rw [show 4 * t + 3 + 4 = 4 * (t + 1) + 3 by ring, h2, h1]
    · have h1 := (hblock t).2.2.2
      have h2 := (hblock (t + 1)).2.2.2
      rw [show 4 * t + 4 + 4 = 4 * (t + 1) + 4 by ring, h2, h1]
  have hsum : ∀ m : ℕ, 1 ≤ m → P14882120261151469124.a m = P14882120261151469124.a (m - 1) + P14882120261151469124.f1 m := by
    intro m hm
    simp only [P14882120261151469124.a, SequenceMachineLib.memo_apply]
    rw [show m + 1 = (m - 1 + 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 = m by omega]
  have hmain : ∀ n : ℕ, (P14882120261151469124.a n : ℤ) = A047388.P13589031924745103338.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hB := hb_step n hn5
        have hFn : P14882120261151469124.f1 n = P14882120261151469124.f1 (n - 4) := by
          have h := hper (n - 4) (by omega)
          rw [show n - 4 + 4 = n by omega] at h
          exact h
        have hs_n := hsum n (by omega)
        have hs_4 := hsum (n - 4) (by omega)
        rw [show n - 4 - 1 = n - 5 by omega] at hs_4
        have hcast_n : (P14882120261151469124.a n : ℤ) = (P14882120261151469124.a (n - 1) : ℤ) + (P14882120261151469124.f1 n : ℤ) := by
          exact_mod_cast hs_n
        have hcast_4 : (P14882120261151469124.a (n - 4) : ℤ) = (P14882120261151469124.a (n - 5) : ℤ) + (P14882120261151469124.f1 (n - 4) : ℤ) := by
          exact_mod_cast hs_4
        have hFnZ : (P14882120261151469124.f1 n : ℤ) = (P14882120261151469124.f1 (n - 4) : ℤ) := by rw [hFn]
        linarith
  intro n
  simp only [A047388, Nat.add_sub_cancel]
  exact hmain n
