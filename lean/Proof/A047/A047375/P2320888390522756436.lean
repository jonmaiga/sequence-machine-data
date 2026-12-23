import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=2` -/
theorem A047375.P2320888390522756436.correct : A047375.P2320888390522756436.Spec := by
  intro n
  have hf0 : P2320888390522756436.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 4, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P2320888390522756436.f1] using h
  have hf1 : P2320888390522756436.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 4, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P2320888390522756436.f1] using h
  have hf2 : P2320888390522756436.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 4, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P2320888390522756436.f1] using h
  have hf3 : P2320888390522756436.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 4, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P2320888390522756436.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P2320888390522756436.f1 k = SequenceMachineLib.digitalRoot (P2320888390522756436.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 4, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P2320888390522756436.f1, hlt] using h
  have hdr_le : ∀ z : ℤ, SequenceMachineLib.digitalRoot z ≤ 9 := by
    intro z
    unfold SequenceMachineLib.digitalRoot
    split_ifs with hz
    · omega
    · have hlt := Nat.mod_lt (z.natAbs - 1) (show 0 < 9 by norm_num)
      omega
  have hdr_id : ∀ m : ℕ, m ≤ 9 → SequenceMachineLib.digitalRoot (m : ℤ) = m := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      norm_num [SequenceMachineLib.digitalRoot]
    · have hm1 : 1 ≤ m := by omega
      have hlt : m - 1 < 9 := by omega
      have hne : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
      have hcast : (m : ℤ).natAbs = m := by simp
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, hcast, Nat.mod_eq_of_lt hlt]
      omega
  have hf_le : ∀ k, P2320888390522756436.f1 k ≤ 9 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        rw [hFrec k hk4]
        exact hdr_le _
  have hFperiod : ∀ k, 4 ≤ k → P2320888390522756436.f1 k = P2320888390522756436.f1 (k - 3) := by
    intro k hk
    rw [hFrec k hk, hdr_id _ (hf_le (k - 3))]
  have hA_apply : ∀ n, P2320888390522756436.a n = ∑ j ∈ Finset.range (n + 1), P2320888390522756436.f1 j := by
    intro n
    simp [P2320888390522756436.a]
  have hAstep : ∀ n, 1 ≤ n → (P2320888390522756436.a n : ℤ) = (P2320888390522756436.a (n - 1) : ℤ) + (P2320888390522756436.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P2320888390522756436.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P2320888390522756436.a 1 : ℤ) = 4 := by
    have h := hAstep 1 (by norm_num)
    simpa [hf1, ha0] using h
  have ha2 : (P2320888390522756436.a 2 : ℤ) = 5 := by
    have h := hAstep 2 (by norm_num)
    simpa [hf2, ha1] using h
  have ha3 : (P2320888390522756436.a 3 : ℤ) = 7 := by
    have h := hAstep 3 (by norm_num)
    simpa [hf3, ha2] using h
  have hb0 : A047375.P15012479228159849092.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have hb1 : A047375.P15012479228159849092.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have hb2 : A047375.P15012479228159849092.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have hb3 : A047375.P15012479228159849092.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047375.P15012479228159849092.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047375.P15012479228159849092.a k = A047375.P15012479228159849092.a (k - 1) + A047375.P15012479228159849092.a (k - 3) - A047375.P15012479228159849092.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 4, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 3 < k := by omega
    have h3 : k - 4 < k := by omega
    simpa [A047375.P15012479228159849092.a, h1, h2, h3] using h
  have hmain : ∀ k, (P2320888390522756436.a k : ℤ) = A047375.P15012479228159849092.a k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have hstepA := hAstep m (by omega)
        have hstepA3 := hAstep (m - 3) (by omega)
        have hm43 : m - 3 - 1 = m - 4 := by omega
        rw [hm43] at hstepA3
        have hfcast : (P2320888390522756436.f1 m : ℤ) = (P2320888390522756436.f1 (m - 3) : ℤ) := by
          exact_mod_cast hFperiod m hm4
        have hbrec := hBrec m hm4
        linarith [hstepA, hstepA3, ih1, ih3, ih4, hfcast, hbrec]
  rw [hmain n]
  simp [A047375]
