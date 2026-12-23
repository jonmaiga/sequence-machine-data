import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047236.P3273217912885913168.correct : A047236.P3273217912885913168.Spec := by
  intro n
  show (P3273217912885913168.a n : ℤ) = P292911758985986532.a n
  have hf0 : P3273217912885913168.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P3273217912885913168.f1] using h
  have hf1 : P3273217912885913168.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P3273217912885913168.f1] using h
  have hf2 : P3273217912885913168.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P3273217912885913168.f1] using h
  have hf3 : P3273217912885913168.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P3273217912885913168.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P3273217912885913168.f1 k = SequenceMachineLib.digitalRoot (P3273217912885913168.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P3273217912885913168.f1, hlt] using h
  have hFform : ∀ k, P3273217912885913168.f1 k = if k % 3 = 0 then (if k = 0 then 1 else 3) else if k % 3 = 1 then 1 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h0 : (k - 3) % 3 = 0
        · have hk0 : k % 3 = 0 := by omega
          have hk3ne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne]
          norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h1 : (k - 3) % 3 = 1
          · have hk1 : k % 3 = 1 := by omega
            have hk0 : k % 3 ≠ 0 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 ≠ 1 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
  have hb0 : P292911758985986532.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P292911758985986532.a] using h
  have hb1 : P292911758985986532.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P292911758985986532.a] using h
  have hb2 : P292911758985986532.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P292911758985986532.a] using h
  have hb3 : P292911758985986532.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P292911758985986532.a] using h
  have hBrec : ∀ k, 4 ≤ k → P292911758985986532.a k = P292911758985986532.a (k - 1) + P292911758985986532.a (k - 3) - P292911758985986532.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P292911758985986532.a, h1, h3, h4] using h
  have hA_apply : ∀ n, P3273217912885913168.a n = ∑ j ∈ Finset.range (n + 1), P3273217912885913168.f1 j := by
    intro n
    simp [P3273217912885913168.a]
  have hAstep : ∀ n, 1 ≤ n → (P3273217912885913168.a n : ℤ) = (P3273217912885913168.a (n - 1) : ℤ) + (P3273217912885913168.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P3273217912885913168.a 0 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P3273217912885913168.a 1 : ℤ) = 2 := by
    have h := hAstep 1 (by omega)
    norm_num [hf1, ha0] at h
    exact h
  have ha2 : (P3273217912885913168.a 2 : ℤ) = 4 := by
    have h := hAstep 2 (by omega)
    norm_num [hf2, ha1] at h
    exact h
  have ha3 : (P3273217912885913168.a 3 : ℤ) = 7 := by
    have h := hAstep 3 (by omega)
    norm_num [hf3, ha2] at h
    exact h
  have key : ∀ n, (P3273217912885913168.a n : ℤ) = P292911758985986532.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hstep := hAstep n (by omega)
        have hstep3 := hAstep (n - 3) (by omega)
        have h34 : n - 3 - 1 = n - 4 := by omega
        rw [h34] at hstep3
        have hbrec := hBrec n hn4
        have hf_eq : (P3273217912885913168.f1 n : ℤ) = (P3273217912885913168.f1 (n - 3) : ℤ) := by
          rw [hFrec n hn4, hFform (n - 3)]
          by_cases h0 : (n - 3) % 3 = 0
          · have hne : n - 3 ≠ 0 := by omega
            simp [h0, hne]
            norm_num [SequenceMachineLib.digitalRoot]
          · by_cases h1 : (n - 3) % 3 = 1
            · simp [h0, h1]
              norm_num [SequenceMachineLib.digitalRoot]
            · simp [h0, h1]
              norm_num [SequenceMachineLib.digitalRoot]
        linarith [hstep, hf_eq, hbrec, ih1, ih3, ih4, hstep3]
  exact key n
