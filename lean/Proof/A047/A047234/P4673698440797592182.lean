import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=2` -/
theorem A047234.P4673698440797592182.correct : A047234.P4673698440797592182.Spec := by
  have hfv0 : P4673698440797592182.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P4673698440797592182.f1] using h
  have hfv1 : P4673698440797592182.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P4673698440797592182.f1] using h
  have hfv2 : P4673698440797592182.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P4673698440797592182.f1] using h
  have hfv3 : P4673698440797592182.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P4673698440797592182.f1] using h
  have hf_rec : ∀ k, 4 ≤ k → P4673698440797592182.f1 k = SequenceMachineLib.digitalRoot (P4673698440797592182.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P4673698440797592182.f1, hlt] using h
  have hbv0 : A047234.P14533108991925136628.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hbv1 : A047234.P14533108991925136628.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hbv2 : A047234.P14533108991925136628.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hbv3 : A047234.P14533108991925136628.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb_rec : ∀ k, 4 ≤ k → A047234.P14533108991925136628.a k = A047234.P14533108991925136628.a (k - 1) + A047234.P14533108991925136628.a (k - 3) - A047234.P14533108991925136628.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 4, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047234.P14533108991925136628.a, h1, h3, h4] using h
  have hA_apply : ∀ n, P4673698440797592182.a n = ∑ j ∈ Finset.range (n + 1), P4673698440797592182.f1 j := by
    intro n
    simp [P4673698440797592182.a]
  have hAstep : ∀ n, 1 ≤ n → (P4673698440797592182.a n : ℤ) = (P4673698440797592182.a (n - 1) : ℤ) + (P4673698440797592182.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P4673698440797592182.a 0 = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hfv0, hfv1, hfv2, hfv3]
  have ha1 : P4673698440797592182.a 1 = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hfv0, hfv1, hfv2, hfv3]
  have ha2 : P4673698440797592182.a 2 = 4 := by
    norm_num [hA_apply, Finset.sum_range_succ, hfv0, hfv1, hfv2, hfv3]
  have ha3 : P4673698440797592182.a 3 = 6 := by
    norm_num [hA_apply, Finset.sum_range_succ, hfv0, hfv1, hfv2, hfv3]
  have hdr_id : ∀ m : ℕ, m ≤ 9 → SequenceMachineLib.digitalRoot (m : ℤ) = m := by
    intro m hm
    interval_cases m <;> norm_num [SequenceMachineLib.digitalRoot]
  have hf_bound : ∀ k, P4673698440797592182.f1 k ≤ 9 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hfv0, hfv1, hfv2, hfv3]
      · have hk4 : 4 ≤ k := by omega
        rw [hf_rec k hk4]
        unfold SequenceMachineLib.digitalRoot
        split
        · norm_num
        · have hmod : (((P4673698440797592182.f1 (k - 3) : ℤ).natAbs - 1) % 9) < 9 := Nat.mod_lt _ (by norm_num)
          omega
  have key : ∀ n, (P4673698440797592182.a n : ℤ) = A047234.P14533108991925136628.a n ∧ (1 ≤ n → (P4673698440797592182.f1 n : ℤ) = A047234.P14533108991925136628.a n - A047234.P14533108991925136628.a (n - 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hbv0, hbv1, hbv2, hbv3, hfv0, hfv1, hfv2, hfv3] <;> norm_num
      · have hk4 : 4 ≤ n := by omega
        have ih1 := (ih (n - 1) (by omega)).1
        have ih3 := ih (n - 3) (by omega)
        have hdiff3 : (P4673698440797592182.f1 (n - 3) : ℤ) = A047234.P14533108991925136628.a (n - 3) - A047234.P14533108991925136628.a (n - 4) := by
          have h := ih3.2 (by omega)
          have e : n - 3 - 1 = n - 4 := by omega
          rw [e] at h
          exact h
        have hfn : (P4673698440797592182.f1 n : ℤ) = (P4673698440797592182.f1 (n - 3) : ℤ) := by
          have hnat := hf_rec n hk4
          rw [hdr_id (P4673698440797592182.f1 (n - 3)) (hf_bound (n - 3))] at hnat
          exact_mod_cast hnat
        have hB := hb_rec n hk4
        have hdiffn : (P4673698440797592182.f1 n : ℤ) = A047234.P14533108991925136628.a n - A047234.P14533108991925136628.a (n - 1) := by
          rw [hfn, hdiff3, hB]
          ring
        have han : (P4673698440797592182.a n : ℤ) = A047234.P14533108991925136628.a n := by
          have hAst := hAstep n (by omega)
          rw [hAst, ih1, hdiffn]
          ring
        exact ⟨han, fun _ => hdiffn⟩
  intro n
  have hn := (key n).1
  simpa [A047234] using hn
