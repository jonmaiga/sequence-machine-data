import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047342.P6631798075899503263.correct : A047342.P6631798075899503263.Spec := by
  intro n
  have heq : ∀ m : ℕ, A047342 (m + 1) = A047342.P2366620083164869497.a m := by
    intro m
    simp [A047342]
  rw [heq n]
  have hf0 : P6631798075899503263.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P6631798075899503263.f1] using h
  have hf1 : P6631798075899503263.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P6631798075899503263.f1] using h
  have hf2 : P6631798075899503263.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P6631798075899503263.f1] using h
  have hf3 : P6631798075899503263.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P6631798075899503263.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P6631798075899503263.f1 k = SequenceMachineLib.digitalRoot (P6631798075899503263.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 3, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P6631798075899503263.f1, hlt] using h
  have hB0 : A047342.P2366620083164869497.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hB1 : A047342.P2366620083164869497.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hB2 : A047342.P2366620083164869497.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hB3 : A047342.P2366620083164869497.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047342.P2366620083164869497.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047342.P2366620083164869497.a k = A047342.P2366620083164869497.a (k - 1) + A047342.P2366620083164869497.a (k - 3) - A047342.P2366620083164869497.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047342.P2366620083164869497.a, h1, h3, h4] using h
  have hdr1 : SequenceMachineLib.digitalRoot (1 : ℤ) = 1 := by
    norm_num [SequenceMachineLib.digitalRoot]
  have hdr3 : SequenceMachineLib.digitalRoot (3 : ℤ) = 3 := by
    norm_num [SequenceMachineLib.digitalRoot]
  have hFform : ∀ k, P6631798075899503263.f1 k = if k = 0 then 0 else if k % 3 = 2 then 1 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h2 : (k - 3) % 3 = 2
        · have hk2 : k % 3 = 2 := by omega
          have hne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h2, hk2, hne, hkne, hdr1]
        · have hk2 : k % 3 ≠ 2 := by omega
          have hne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h2, hk2, hne, hkne, hdr3]
  have hA_apply : ∀ n, P6631798075899503263.a n = ∑ j ∈ Finset.range (n + 1), P6631798075899503263.f1 j := by
    intro n
    simp [P6631798075899503263.a]
  have hAstep : ∀ n, 1 ≤ n → (P6631798075899503263.a n : ℤ) = (P6631798075899503263.a (n - 1) : ℤ) + (P6631798075899503263.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P6631798075899503263.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P6631798075899503263.a 1 : ℤ) = 3 := by
    have h := hAstep 1 (by omega)
    simpa [ha0, hf1] using h
  have ha2 : (P6631798075899503263.a 2 : ℤ) = 4 := by
    have h := hAstep 2 (by omega)
    simpa [ha1, hf2] using h
  have ha3 : (P6631798075899503263.a 3 : ℤ) = 7 := by
    have h := hAstep 3 (by omega)
    simpa [ha2, hf3] using h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hk : n < 4
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
    · have hk4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have hBn := hBrec n hk4
      have hstep := hAstep n (by omega)
      have hstep3 : (P6631798075899503263.a (n - 3) : ℤ) = (P6631798075899503263.a (n - 4) : ℤ) + (P6631798075899503263.f1 (n - 3) : ℤ) := by
        have h := hAstep (n - 3) (by omega)
        have e : n - 3 - 1 = n - 4 := by omega
        rw [e] at h
        exact h
      have hf_eq : P6631798075899503263.f1 n = P6631798075899503263.f1 (n - 3) := by
        rw [hFrec n hk4, hFform (n - 3)]
        by_cases h2 : (n - 3) % 3 = 2
        · have hne : n - 3 ≠ 0 := by omega
          simp [h2, hne, hdr1]
        · have hne : n - 3 ≠ 0 := by omega
          simp [h2, hne, hdr3]
      have hf_eqZ : (P6631798075899503263.f1 n : ℤ) = (P6631798075899503263.f1 (n - 3) : ℤ) := by
        exact_mod_cast hf_eq
      rw [hBn, ← ih1, ← ih3, ← ih4, hstep, hstep3, hf_eqZ]
      ring
