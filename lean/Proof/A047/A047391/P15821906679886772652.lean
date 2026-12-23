import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-a(n%3)]` with `a(0)=1, a(1)=2, a(2)=2` -/
theorem A047391.P15821906679886772652.correct : A047391.P15821906679886772652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h0 : P15821906679886772652.f1 0 = 1 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 2] : List ℤ)
        (fun n f1 => 4 - f1 (n % 3))
        (show (0 : ℕ) < ([1, 2, 2] : List ℤ).length by decide)
      simpa [P15821906679886772652.f1] using h
    have h1v : P15821906679886772652.f1 1 = 2 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 2] : List ℤ)
        (fun n f1 => 4 - f1 (n % 3))
        (show (1 : ℕ) < ([1, 2, 2] : List ℤ).length by decide)
      simpa [P15821906679886772652.f1] using h
    have h2v : P15821906679886772652.f1 2 = 2 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 2] : List ℤ)
        (fun n f1 => 4 - f1 (n % 3))
        (show (2 : ℕ) < ([1, 2, 2] : List ℤ).length by decide)
      simpa [P15821906679886772652.f1] using h
    have hf : ∀ m : ℕ, P15821906679886772652.f1 m =
        if m = 0 then 1 else if m % 3 = 0 then 3 else 2 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihf =>
        by_cases hm : m < 3
        · interval_cases m <;> simp [h0, h1v, h2v]
        · have hm3 : 3 ≤ m := by omega
          have hlt : m % 3 < m := by omega
          have hfm : P15821906679886772652.f1 m =
              4 - P15821906679886772652.f1 (m % 3) := by
            have hle : ([1, 2, 2] : List ℤ).length ≤ m := by
              simp
              omega
            have h := SequenceMachineLib.rec_of_le ([1, 2, 2] : List ℤ)
              (fun n f1 => 4 - f1 (n % 3)) hle
            simpa [P15821906679886772652.f1, hlt] using h
          have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rw [hfm]
          rcases hmod with hm0 | hm0 | hm0 <;>
            simp [hm0, h0, h1v, h2v, show m ≠ 0 by omega]
    by_cases hn : n < 3
    · interval_cases n <;>
        simp [P15821906679886772652.a, A047391,
          P4342711291905320168.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, h0, h1v, h2v] <;>
        norm_num [P15821906679886772652.a, A047391,
          P4342711291905320168.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, h0, h1v, h2v]
    · have hn3 : 3 ≤ n := by omega
      have hstep : ∀ k : ℕ, 1 ≤ k →
          P15821906679886772652.a k = P15821906679886772652.a (k - 1) +
            P15821906679886772652.f1 k := by
        intro k hk
        have hk1 : (k - 1) + 1 = k := by omega
        have h1 : P15821906679886772652.a k =
            ∑ j ∈ Finset.range (k + 1), P15821906679886772652.f1 j := by
          simp [P15821906679886772652.a]
        have h2 : P15821906679886772652.a (k - 1) =
            ∑ j ∈ Finset.range ((k - 1) + 1), P15821906679886772652.f1 j := by
          simp [P15821906679886772652.a]
        rw [h1, h2, hk1, Finset.sum_range_succ]
      have e1 := hstep n (by omega)
      have e2 : P15821906679886772652.a (n - 1) =
          P15821906679886772652.a (n - 2) + P15821906679886772652.f1 (n - 1) := by
        have h := hstep (n - 1) (by omega)
        have hs : (n - 1) - 1 = n - 2 := by omega
        rw [hs] at h
        exact h
      have e3 : P15821906679886772652.a (n - 2) =
          P15821906679886772652.a (n - 3) + P15821906679886772652.f1 (n - 2) := by
        have h := hstep (n - 2) (by omega)
        have hs : (n - 2) - 1 = n - 3 := by omega
        rw [hs] at h
        exact h
      have hsum3 : P15821906679886772652.f1 (n - 2) +
          P15821906679886772652.f1 (n - 1) + P15821906679886772652.f1 n = 7 := by
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with hm0 | hm0 | hm0
        · have e2 : (n - 2) % 3 = 1 := by omega
          have e1 : (n - 1) % 3 = 2 := by omega
          simp [hf, e2, e1, hm0, show n - 2 ≠ 0 by omega,
            show n - 1 ≠ 0 by omega, show n ≠ 0 by omega]
        · have e2 : (n - 2) % 3 = 2 := by omega
          have e1 : (n - 1) % 3 = 0 := by omega
          simp [hf, e2, e1, hm0, show n - 2 ≠ 0 by omega,
            show n - 1 ≠ 0 by omega, show n ≠ 0 by omega]
        · have e2 : (n - 2) % 3 = 0 := by omega
          have e1 : (n - 1) % 3 = 1 := by omega
          simp [hf, e2, e1, hm0, show n - 2 ≠ 0 by omega,
            show n - 1 ≠ 0 by omega, show n ≠ 0 by omega]
      have ha_step : P15821906679886772652.a n =
          P15821906679886772652.a (n - 3) + 7 := by omega
      have ih' := ih (n - 3) (by omega)
      have hR : A047391 (n + 1) =
          A047391 ((n - 3) + 1) + 7 := by
        have hc : (((n - 3 : ℕ) : ℤ)) = (n : ℤ) - 3 := by omega
        have hs1 : n + 1 - 1 = n := by omega
        have hs2 : (n - 3) + 1 - 1 = n - 3 := by omega
        have harg : ((4 * (n + 1) : ℤ) - 1 : ℚ) / 3 =
            ((4 * (((n - 3 : ℕ) : ℤ) + 1) : ℤ) - 1 : ℚ) / 3 +
              ((4 : ℤ) : ℚ) := by
          rw [hc]
          push_cast
          ring
        simp only [A047391, P4342711291905320168.a,
          SequenceMachineLib.memo_apply]
        rw [hs1, hs2, harg, Int.floor_add_intCast, hc]
        ring
      rw [ha_step, hR, ih']
