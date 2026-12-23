import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{d}[n, C(2, #)]+1]` -/
theorem A047346.P17220875959098968958.correct : A047346.P17220875959098968958.Spec := by
  intro n
  have hf1def : ∀ k : ℕ, P17220875959098968958.f1 k = (∑ d ∈ Nat.divisors k, Nat.choose 2 d) + 1 := by
    intro k
    simp [P17220875959098968958.f1, P17220875959098968958.f2]
  have hsumchoose : ∀ k : ℕ, k ≠ 0 → (∑ d ∈ Nat.divisors k, Nat.choose 2 d) = 2 + (if 2 ∣ k then 1 else 0) := by
    intro k hk
    have hterm : ∀ d ∈ Nat.divisors k, Nat.choose 2 d = (if d = 1 then 2 else 0) + (if d = 2 then 1 else 0) := by
      intro d hd
      have hdvd : d ∣ k := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | hpos
        · exfalso
          apply hk
          simp [h0] at hdvd
          exact hdvd
        · exact hpos
      by_cases h1 : d = 1
      · subst h1
        simp [Nat.choose_one_right]
      · by_cases h2 : d = 2
        · subst h2
          simp [Nat.choose_self]
        · have hlt : 2 < d := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, if_neg h1, if_neg h2]
    have h1mem : (1 : ℕ) ∈ Nat.divisors k := Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩
    have h2mem : (2 : ℕ) ∈ Nat.divisors k ↔ 2 ∣ k := by
      constructor
      · intro h
        exact (Nat.mem_divisors.mp h).1
      · intro h
        exact Nat.mem_divisors.mpr ⟨h, hk⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [h1mem, h2mem, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hf1pos : ∀ k : ℕ, k ≠ 0 → P17220875959098968958.f1 k = 3 + (if 2 ∣ k then 1 else 0) := by
    intro k hk
    rw [hf1def k, hsumchoose k hk]
    split_ifs <;> omega
  have hf1zero : P17220875959098968958.f1 0 = 1 := by
    rw [hf1def 0]
    simp
  have haeq : ∀ k : ℕ, P17220875959098968958.a k = ∑ j ∈ Finset.range (k + 1), P17220875959098968958.f1 j := by
    intro k
    simp [P17220875959098968958.a]
  have hasucc : ∀ k : ℕ, P17220875959098968958.a (k + 1) = P17220875959098968958.a k + P17220875959098968958.f1 (k + 1) := by
    intro k
    rw [haeq (k + 1), haeq k, Finset.sum_range_succ]
  have haform : ∀ m : ℕ, P17220875959098968958.a m = 3 * m + 1 + m / 2 := by
    intro m
    induction m with
    | zero => simp [haeq 0, hf1zero]
    | succ m ihm =>
        rw [hasucc m, ihm, hf1pos (m + 1) (by omega)]
        by_cases h : 2 ∣ (m + 1)
        · rw [if_pos h]; omega
        · rw [if_neg h]; omega
  have htarget : A047346 (n + 1) = ((3 * n + 1 + n / 2 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rcases hk with hk | hk
    · rw [hk]
      have hdiv : (2 * k) / 2 = k := by omega
      rw [hdiv]
      have hm : (2 * k + 1) - 1 = 2 * k := by omega
      simp only [A047346, hm, P15338646507102872476.a, SequenceMachineLib.memo_apply]
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    · rw [hk]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      have hm : (2 * k + 1 + 1) - 1 = 2 * k + 1 := by omega
      simp only [A047346, hm, P15338646507102872476.a, SequenceMachineLib.memo_apply]
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  rw [haform n, htarget]
