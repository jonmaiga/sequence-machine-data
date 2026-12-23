import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{p}[n, C(2, #)]+2]` -/
theorem A047211.P7767494493149643816.correct : A047211.P7767494493149643816.Spec := by
  have hf : ∀ j, P7767494493149643816.f1 j =
      if j ≠ 0 ∧ Even j then 3 else 2 := by
    intro j
    have hsum : (∑ p ∈ Nat.primeFactors j, Nat.choose 2 p) =
        if j ≠ 0 ∧ Even j then 1 else 0 := by
      by_cases hcond : j ≠ 0 ∧ Even j
      · rw [if_pos hcond]
        have h2mem : 2 ∈ Nat.primeFactors j := by
          rw [Nat.mem_primeFactors]
          refine ⟨Nat.prime_two, ?_, hcond.1⟩
          exact even_iff_two_dvd.mp hcond.2
        have hsingle : (∑ p ∈ Nat.primeFactors j, Nat.choose 2 p) =
            Nat.choose 2 2 := by
          apply Finset.sum_eq_single 2
          · intro p hp hp2
            have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
            have hlt : 2 < p := by
              have hge := hprime.two_le
              omega
            exact Nat.choose_eq_zero_of_lt hlt
          · intro hnot
            exact absurd h2mem hnot
        rw [hsingle]
        decide
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro p hp
        have hp2 : p ≠ 2 := by
          intro hpeq
          apply hcond
          rw [hpeq] at hp
          rw [Nat.mem_primeFactors] at hp
          exact ⟨hp.2.2, even_iff_two_dvd.mpr hp.2.1⟩
        have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
        have hlt : 2 < p := by
          have hge := hprime.two_le
          omega
        exact Nat.choose_eq_zero_of_lt hlt
    simp only [P7767494493149643816.f1, P7767494493149643816.f2,
      SequenceMachineLib.memo_apply]
    rw [hsum]
    by_cases hcond : j ≠ 0 ∧ Even j <;> simp [hcond]
  have ha : ∀ m, P7767494493149643816.a m = 2 * (m + 1) + m / 2 := by
    intro m
    induction m with
    | zero =>
      have hf0 : P7767494493149643816.f1 0 = 2 := by
        rw [hf 0]
        simp
      simp only [P7767494493149643816.a, SequenceMachineLib.memo_apply]
      simp [Finset.sum_range_succ, hf0]
    | succ m ih =>
      have hstep : P7767494493149643816.a (m + 1) =
          P7767494493149643816.a m + P7767494493149643816.f1 (m + 1) := by
        simp only [P7767494493149643816.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hstep, ih, hf (m + 1)]
      rcases Nat.even_or_odd (m + 1) with hev | hod
      · rw [if_pos ⟨by omega, hev⟩]
        obtain ⟨k, hk⟩ := hev
        omega
      · have hnot : ¬(m + 1 ≠ 0 ∧ Even (m + 1)) := by
          rintro ⟨-, hev⟩
          obtain ⟨k1, hk1⟩ := hev
          obtain ⟨k2, hk2⟩ := hod
          omega
        rw [if_neg hnot]
        obtain ⟨k, hk⟩ := hod
        omega
  intro n
  rw [ha n]
  have hfloor : A047211 (n + 1) = ((2 * (n + 1) + n / 2 : ℕ) : ℤ) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      have hdiv : (k + k) / 2 = k := by omega
      rw [hdiv]
      simp only [A047211, P10684365419196022645.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · rw [hk]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      simp only [A047211, P10684365419196022645.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  rw [hfloor]
