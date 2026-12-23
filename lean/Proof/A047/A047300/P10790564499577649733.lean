import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047300.P10790564499577649733.correct : A047300.P10790564499577649733.Spec := by
  intro n
  have hf0 : P10790564499577649733.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P10790564499577649733.f1] using h
  have hf1 : P10790564499577649733.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P10790564499577649733.f1] using h
  have hf2 : P10790564499577649733.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P10790564499577649733.f1] using h
  have hf3 : P10790564499577649733.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P10790564499577649733.f1] using h
  have hf4 : P10790564499577649733.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P10790564499577649733.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P10790564499577649733.f1 k = SequenceMachineLib.digitalRoot (P10790564499577649733.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P10790564499577649733.f1, hlt] using h
  have hFle9 : ∀ k, P10790564499577649733.f1 k ≤ 9 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        rw [hFrec k hk5]
        unfold SequenceMachineLib.digitalRoot
        split_ifs <;> omega
  have hdr : ∀ m, SequenceMachineLib.digitalRoot (P10790564499577649733.f1 m : ℤ) = P10790564499577649733.f1 m := by
    intro m
    have hm := hFle9 m
    unfold SequenceMachineLib.digitalRoot
    split_ifs with h0
    · have hz : P10790564499577649733.f1 m = 0 := by exact_mod_cast h0
      omega
    · have hpos : 1 ≤ P10790564499577649733.f1 m := by
        have hne : P10790564499577649733.f1 m ≠ 0 := by
          intro hz
          apply h0
          simp [hz]
        omega
      have hnat : ((P10790564499577649733.f1 m : ℤ).natAbs) = P10790564499577649733.f1 m := by simp
      rw [hnat]
      omega
  have hb0 : A047300.P18184211925873026198.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb1 : A047300.P18184211925873026198.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb2 : A047300.P18184211925873026198.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb3 : A047300.P18184211925873026198.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb4 : A047300.P18184211925873026198.a 4 = 9 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 4, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hBrec : ∀ k, 5 ≤ k → A047300.P18184211925873026198.a k = A047300.P18184211925873026198.a (k - 1) + A047300.P18184211925873026198.a (k - 4) - A047300.P18184211925873026198.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 4, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047300.P18184211925873026198.a, h1, h4, h5] using h
  have hA_apply : ∀ n, P10790564499577649733.a n = ∑ j ∈ Finset.range (n + 1), P10790564499577649733.f1 j := by
    intro n
    simp [P10790564499577649733.a]
  have hAstep : ∀ n, 1 ≤ n → (P10790564499577649733.a n : ℤ) = (P10790564499577649733.a (n - 1) : ℤ) + (P10790564499577649733.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hkey : A047300 (n + 1) = A047300.P18184211925873026198.a n := by simp [A047300]
    rw [hkey]
    by_cases hn : n < 5
    · interval_cases n <;> simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
    · have hn5 : 5 ≤ n := by omega
      have ihB : ∀ m : ℕ, m < n → (P10790564499577649733.a m : ℤ) = A047300.P18184211925873026198.a m := by
        intro m hm
        have h := ih m hm
        simpa [A047300] using h
      have hstepn := hAstep n (by omega)
      have hstep4 := hAstep (n - 4) (by omega)
      have hsub : n - 4 - 1 = n - 5 := by omega
      rw [hsub] at hstep4
      rw [ihB (n - 4) (by omega), ihB (n - 5) (by omega)] at hstep4
      have hfB : (P10790564499577649733.f1 (n - 4) : ℤ) = A047300.P18184211925873026198.a (n - 4) - A047300.P18184211925873026198.a (n - 5) := by linarith
      have hfeq : P10790564499577649733.f1 n = P10790564499577649733.f1 (n - 4) := by rw [hFrec n hn5, hdr (n - 4)]
      rw [hBrec n hn5, hstepn, ihB (n - 1) (by omega), hfeq, hfB]
      ring
