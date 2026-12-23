import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=3` -/
theorem A047340.P15114826624656958991.correct : A047340.P15114826624656958991.Spec := by
  have fv0 : P15114826624656958991.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 1, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by simp)
    simpa [P15114826624656958991.f1] using h
  have fv1 : P15114826624656958991.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 1, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by simp)
    simpa [P15114826624656958991.f1] using h
  have fv2 : P15114826624656958991.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 1, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by simp)
    simpa [P15114826624656958991.f1] using h
  have fv3 : P15114826624656958991.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 1, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by simp)
    simpa [P15114826624656958991.f1] using h
  have fv4 : P15114826624656958991.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 1, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by simp)
    simpa [P15114826624656958991.f1] using h
  have hf : ∀ k : ℕ, P15114826624656958991.f1 k = if k = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 1 else if k % 4 = 3 then 1 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [fv0, fv1, fv2, fv3, fv4]
      · have hn5 : 5 ≤ n := by omega
        have hrec : P15114826624656958991.f1 n = P15114826624656958991.f1 (n - 4) ^ P15114826624656958991.f1 (n - 2) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 1, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := n) (by simpa using hn5)
          simpa [P15114826624656958991.f1, show n - 4 < n by omega, show n - 2 < n by omega] using h
        rw [hrec, IH (n - 4) (by omega), IH (n - 2) (by omega)]
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · have a1 : (n - 4) % 4 = 0 := by omega
          have a2 : (n - 2) % 4 = 2 := by omega
          have b1 : n - 4 ≠ 0 := by omega
          have b2 : n - 2 ≠ 0 := by omega
          have b3 : n ≠ 0 := by omega
          norm_num [a1, a2, b1, b2, b3, hr]
        · have a1 : (n - 4) % 4 = 1 := by omega
          have a2 : (n - 2) % 4 = 3 := by omega
          have b1 : n - 4 ≠ 0 := by omega
          have b2 : n - 2 ≠ 0 := by omega
          have b3 : n ≠ 0 := by omega
          norm_num [a1, a2, b1, b2, b3, hr]
        · have a1 : (n - 4) % 4 = 2 := by omega
          have a2 : (n - 2) % 4 = 0 := by omega
          have b1 : n - 4 ≠ 0 := by omega
          have b2 : n - 2 ≠ 0 := by omega
          have b3 : n ≠ 0 := by omega
          norm_num [a1, a2, b1, b2, b3, hr]
        · have a1 : (n - 4) % 4 = 3 := by omega
          have a2 : (n - 2) % 4 = 1 := by omega
          have b1 : n - 4 ≠ 0 := by omega
          have b2 : n - 2 ≠ 0 := by omega
          have b3 : n ≠ 0 := by omega
          norm_num [a1, a2, b1, b2, b3, hr]
  have hper : ∀ n : ℕ, 5 ≤ n → P15114826624656958991.f1 n = P15114826624656958991.f1 (n - 4) := by
    intro n hn
    rw [hf n, hf (n - 4)]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 : (n - 4) % 4 = 0 := by omega
      have b1 : n - 4 ≠ 0 := by omega
      have b2 : n ≠ 0 := by omega
      norm_num [a1, b1, b2, hr]
    · have a1 : (n - 4) % 4 = 1 := by omega
      have b1 : n - 4 ≠ 0 := by omega
      have b2 : n ≠ 0 := by omega
      norm_num [a1, b1, b2, hr]
    · have a1 : (n - 4) % 4 = 2 := by omega
      have b1 : n - 4 ≠ 0 := by omega
      have b2 : n ≠ 0 := by omega
      norm_num [a1, b1, b2, hr]
    · have a1 : (n - 4) % 4 = 3 := by omega
      have b1 : n - 4 ≠ 0 := by omega
      have b2 : n ≠ 0 := by omega
      norm_num [a1, b1, b2, hr]
  have bv0 : P7029948353706989535.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [P7029948353706989535.a] using h
  have bv1 : P7029948353706989535.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [P7029948353706989535.a] using h
  have bv2 : P7029948353706989535.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [P7029948353706989535.a] using h
  have bv3 : P7029948353706989535.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [P7029948353706989535.a] using h
  have bv4 : P7029948353706989535.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [P7029948353706989535.a] using h
  have hBrec : ∀ n : ℕ, 5 ≤ n → P7029948353706989535.a n = P7029948353706989535.a (n - 1) + P7029948353706989535.a (n - 4) - P7029948353706989535.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    simpa [P7029948353706989535.a, show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega] using h
  have hmain : ∀ n : ℕ, P7029948353706989535.a n = ((∑ j ∈ Finset.range (n + 1), P15114826624656958991.f1 j : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [Finset.sum_range_succ, fv0, fv1, fv2, fv3, fv4, bv0, bv1, bv2, bv3, bv4]
      · have hn5 : 5 ≤ n := by omega
        have hs1 : (∑ j ∈ Finset.range (n + 1), P15114826624656958991.f1 j) = (∑ j ∈ Finset.range ((n - 1) + 1), P15114826624656958991.f1 j) + P15114826624656958991.f1 n := by
          rw [show (n - 1) + 1 = n by omega]
          exact Finset.sum_range_succ _ _
        have hs4 : (∑ j ∈ Finset.range ((n - 4) + 1), P15114826624656958991.f1 j) = (∑ j ∈ Finset.range ((n - 5) + 1), P15114826624656958991.f1 j) + P15114826624656958991.f1 (n - 4) := by
          rw [show (n - 5) + 1 = n - 4 by omega]
          exact Finset.sum_range_succ _ _
        rw [hBrec n hn5, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega), hs1, hs4, hper n hn5]
        push_cast
        ring
  intro n
  simp only [P15114826624656958991.a, SequenceMachineLib.memo_apply, A047340, Nat.add_sub_cancel]
  exact (hmain n).symm
