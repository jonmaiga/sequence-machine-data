import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=6, a(4)=7` -/
theorem A047293.P18107228942131173616.correct : A047293.P18107228942131173616.Spec := by
  have hA : ∀ n : ℕ, A047293 (n + 1) = (((7 * n + 3) / 4 : ℕ) : ℤ) := by
    intro n
    have hdef : A047293 (n + 1) = ⌊(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌋ := by
      simp only [A047293, P14738419033984554259.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hdef]
    set c : ℕ := (7 * n + 3) / 2 with hcdef
    set m : ℕ := (7 * n + 3) / 4 with hmdef
    have hc1 : 2 * c ≤ 7 * n + 3 := by omega
    have hc2 : 7 * n + 2 ≤ 2 * c := by omega
    have hcm1 : 2 * m ≤ c := by omega
    have hcm2 : c ≤ 2 * m + 1 := by omega
    have hceil : ⌈(7 * n + 2 : ℚ) / 2⌉ = (c : ℤ) := by
      rw [Int.ceil_eq_iff]
      have hc1q : (2 : ℚ) * (c : ℚ) ≤ 7 * (n : ℚ) + 3 := by exact_mod_cast hc1
      have hc2q : 7 * (n : ℚ) + 2 ≤ 2 * (c : ℚ) := by exact_mod_cast hc2
      push_cast
      constructor <;> linarith
    have hfloor : ⌊((c : ℤ) : ℚ) / 2⌋ = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      have hcm1q : (2 : ℚ) * (m : ℚ) ≤ (c : ℚ) := by exact_mod_cast hcm1
      have hcm2q : (c : ℚ) ≤ 2 * (m : ℚ) + 1 := by exact_mod_cast hcm2
      push_cast
      constructor <;> linarith
    rw [hceil, hfloor]
  have hmain : ∀ n : ℕ, P18107228942131173616.a n = (((7 * n + 3) / 4 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [P18107228942131173616.a, SequenceMachineLib.rec_of_lt]
      · have hn5 : 5 ≤ n := by omega
        have ha : P18107228942131173616.a n = P18107228942131173616.a (n - 1) + P18107228942131173616.a (n - 4) - P18107228942131173616.a (n - 5) := by
          have hlen : ([0, 2, 4, 6, 7] : List ℤ).length ≤ n := by
            show 5 ≤ n
            omega
          have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
          have h1 : n - 1 < n := by omega
          have h4 : n - 4 < n := by omega
          have h5 : n - 5 < n := by omega
          simpa [P18107228942131173616.a, h1, h4, h5] using h
        rw [ha, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
        obtain ⟨t, r, hr, hk⟩ : ∃ t r, r < 4 ∧ k = 4 * t + r := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
        rw [hk]
        interval_cases r <;> omega
  show ∀ n, P18107228942131173616.a n = A047293 (n + 1)
  intro n
  rw [hmain n, hA n]
