import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1` -/
theorem A047212.P930834704315438459.correct : A047212.P930834704315438459.Spec := by
  intro n
  show (P930834704315438459.a n : ℤ) = P2417433116165128359.a n
  have hf0 : P930834704315438459.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P930834704315438459.f1] using h
  have hf1 : P930834704315438459.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P930834704315438459.f1] using h
  have hf2 : P930834704315438459.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P930834704315438459.f1] using h
  have hf3 : P930834704315438459.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P930834704315438459.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P930834704315438459.f1 k = SequenceMachineLib.digitalRoot (P930834704315438459.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 2, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P930834704315438459.f1, hlt] using h
  have hFform : ∀ k, P930834704315438459.f1 k = if k % 3 = 0 then (if k = 0 then 0 else 1) else 2 := by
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
          simp [h0, hk0, hk3ne, hkne, SequenceMachineLib.digitalRoot]
        · have hk0 : k % 3 ≠ 0 := by omega
          simp [h0, hk0, SequenceMachineLib.digitalRoot]
  have hb0 : P2417433116165128359.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 4, 5] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P2417433116165128359.a] using h
  have hb1 : P2417433116165128359.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 4, 5] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P2417433116165128359.a] using h
  have hb2 : P2417433116165128359.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 4, 5] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P2417433116165128359.a] using h
  have hb3 : P2417433116165128359.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 4, 5] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P2417433116165128359.a] using h
  have hBrec : ∀ k, 4 ≤ k → P2417433116165128359.a k = P2417433116165128359.a (k - 1) + P2417433116165128359.a (k - 3) - P2417433116165128359.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 4, 5] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P2417433116165128359.a, h1, h3, h4] using h
  have hA_apply : ∀ n, P930834704315438459.a n = ∑ j ∈ Finset.range (n + 1), P930834704315438459.f1 j := by
    intro n
    simp [P930834704315438459.a]
  have hAstep : ∀ n, 1 ≤ n → (P930834704315438459.a n : ℤ) = (P930834704315438459.a (n - 1) : ℤ) + (P930834704315438459.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P930834704315438459.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, hf0]
  have ha1 : (P930834704315438459.a 1 : ℤ) = 2 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have ha2 : (P930834704315438459.a 2 : ℤ) = 4 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : (P930834704315438459.a 3 : ℤ) = 5 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have hAn := hAstep n (by omega)
      have hBn := hBrec n hn4
      have hstep3 : (P930834704315438459.a (n - 3) : ℤ) = (P930834704315438459.a (n - 4) : ℤ) + (P930834704315438459.f1 (n - 3) : ℤ) := by
        have h := hAstep (n - 3) (by omega)
        have e : n - 3 - 1 = n - 4 := by omega
        rw [e] at h
        exact h
      have hf_eq : (P930834704315438459.f1 n : ℤ) = (P930834704315438459.f1 (n - 3) : ℤ) := by
        rw [hFform n, hFform (n - 3)]
        by_cases hmod : n % 3 = 0
        · have hmod3 : (n - 3) % 3 = 0 := by omega
          have hn0 : n ≠ 0 := by omega
          have hn30 : n - 3 ≠ 0 := by omega
          simp [hmod, hmod3, hn0, hn30]
        · have hmod3 : (n - 3) % 3 ≠ 0 := by omega
          simp [hmod, hmod3]
      linarith
