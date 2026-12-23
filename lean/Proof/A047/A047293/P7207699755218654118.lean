import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(∑[1/gcd(2, n)]+n)` -/
theorem A047293.P7207699755218654118.correct : A047293.P7207699755218654118.Spec := by
  intro n
  have hf_even : ∀ k : ℕ, P7207699755218654118.f1 (2 * k) = 1 / 2 := by
    intro k
    have hg : Nat.gcd 2 (2 * k) = 2 := by
      rw [Nat.gcd_rec]
      have hm : (2 * k) % 2 = 0 := by omega
      rw [hm]
      simp
    simp only [P7207699755218654118.f1, SequenceMachineLib.memo_apply, hg]
    norm_num
  have hf_odd : ∀ k : ℕ, P7207699755218654118.f1 (2 * k + 1) = 1 := by
    intro k
    have hg : Nat.gcd 2 (2 * k + 1) = 1 := by
      rw [Nat.gcd_rec]
      have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [hm]
      simp
    simp only [P7207699755218654118.f1, SequenceMachineLib.memo_apply, hg]
    norm_num
  have hsum : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m + 1), P7207699755218654118.f1 j =
        (3 * (m : ℚ) + 1) / 2) ∧
      (∑ j ∈ Finset.range (2 * m + 2), P7207699755218654118.f1 j =
        3 * ((m : ℚ) + 1) / 2) := by
    intro m
    induction m with
    | zero =>
      have hf0 : P7207699755218654118.f1 0 = 1 / 2 := hf_even 0
      have hf1 : P7207699755218654118.f1 1 = 1 := hf_odd 0
      constructor
      · norm_num [Finset.sum_range_succ, hf0]
      · norm_num [Finset.sum_range_succ, hf0, hf1]
    | succ m ih =>
      obtain ⟨ihE, ihO⟩ := ih
      have hfm : P7207699755218654118.f1 (2 * m + 2) = 1 / 2 := by
        have e : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [e]
        exact hf_even (m + 1)
      have hE : ∑ j ∈ Finset.range (2 * (m + 1) + 1), P7207699755218654118.f1 j =
          (3 * ((m + 1 : ℕ) : ℚ) + 1) / 2 := by
        have idx : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
        rw [idx, Finset.sum_range_succ, ihO, hfm]
        push_cast
        ring
      have hO : ∑ j ∈ Finset.range (2 * (m + 1) + 2), P7207699755218654118.f1 j =
          3 * (((m + 1 : ℕ) : ℚ) + 1) / 2 := by
        have idx : 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 := by ring
        rw [idx, Finset.sum_range_succ, hE, hf_odd (m + 1)]
        push_cast
        ring
      exact ⟨hE, hO⟩
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by
    have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod with hm | hm
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    simp only [P7207699755218654118.a, SequenceMachineLib.memo_apply,
      A047293, A047293.P14738419033984554259.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [(hsum m).1]
    have hceil : ⌈(7 * ((2 * m : ℕ) : ℚ) + 2) / 2⌉ = 7 * (m : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil]
    congr 1
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    simp only [P7207699755218654118.a, SequenceMachineLib.memo_apply,
      A047293, A047293.P14738419033984554259.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [(hsum m).2]
    have hceil : ⌈(7 * ((2 * m + 1 : ℕ) : ℚ) + 2) / 2⌉ = 7 * (m : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil]
    congr 1
    push_cast
    ring
