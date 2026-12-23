import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-gcd(2, n)]-3` -/
theorem A047345.P17846984249905795024.correct : A047345.P17846984249905795024.Spec := by
  intro n
  have hf_even : ∀ j : ℕ, Even j → P17846984249905795024.f1 j = 3 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hgcd : Nat.gcd 2 j = 2 := by
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left 2 j
      · apply Nat.dvd_gcd (dvd_refl 2)
        rw [hk]
        exact ⟨k, by ring⟩
    simp only [P17846984249905795024.f1, SequenceMachineLib.memo_apply, hgcd]
    norm_num
  have hf_odd : ∀ j : ℕ, Odd j → P17846984249905795024.f1 j = 4 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hgcd : Nat.gcd 2 j = 1 := by
      have hdvd : Nat.gcd 2 j ∣ 2 := Nat.gcd_dvd_left 2 j
      have hmem : Nat.gcd 2 j ∈ Nat.divisors 2 :=
        Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
      have hdiv : Nat.divisors 2 = {1, 2} := by decide
      rw [hdiv] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h
      · exfalso
        have hdvdj : Nat.gcd 2 j ∣ j := Nat.gcd_dvd_right 2 j
        rw [h] at hdvdj
        obtain ⟨t, ht⟩ := hdvdj
        omega
    simp only [P17846984249905795024.f1, SequenceMachineLib.memo_apply, hgcd]
    norm_num
  have ha_succ : ∀ m : ℕ, P17846984249905795024.a (m + 1) =
      P17846984249905795024.a m + P17846984249905795024.f1 (m + 1) := by
    intro m
    simp only [P17846984249905795024.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hpair : ∀ m : ℕ, P17846984249905795024.f1 (m + 1) +
      P17846984249905795024.f1 (m + 2) = 7 := by
    intro m
    rcases Nat.even_or_odd (m + 1) with h | h
    · have h2 : Odd (m + 2) := by
        obtain ⟨k, hk⟩ := h
        refine ⟨k, ?_⟩
        omega
      rw [hf_even _ h, hf_odd _ h2]
      norm_num
    · have h2 : Even (m + 2) := by
        obtain ⟨k, hk⟩ := h
        refine ⟨k + 1, ?_⟩
        omega
      rw [hf_odd _ h, hf_even _ h2]
      norm_num
  have hA : ∀ m : ℕ, A047345 (m + 2 + 1) =
      A047345 (m + 1) + 7 := by
    intro m
    simp only [A047345, P6949138983340683766.a,
      SequenceMachineLib.memo_apply]
    have e1 : m + 2 + 1 - 1 = m + 2 := by omega
    have e2 : m + 1 - 1 = m := by omega
    rw [e1, e2]
    have e : (7 * ((m + 2 : ℕ) : ℚ)) / 2 = (7 * (m : ℚ)) / 2 + 7 := by
      push_cast
      ring
    rw [e]
    simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · norm_num [P17846984249905795024.a, P17846984249905795024.f1,
        A047345, P6949138983340683766.a, Finset.sum_range_succ]
    · norm_num [P17846984249905795024.a, P17846984249905795024.f1,
        A047345, P6949138983340683766.a, Finset.sum_range_succ]
    · have hn := ih n (by omega)
      show P17846984249905795024.a (n + 2) = A047345 (n + 2 + 1)
      rw [hA n, ← hn]
      have ha2 : P17846984249905795024.a (n + 2) =
          P17846984249905795024.a n + P17846984249905795024.f1 (n + 1) +
            P17846984249905795024.f1 (n + 2) := by
        have h1 := ha_succ n
        have h2 := ha_succ (n + 1)
        have h2' : P17846984249905795024.a (n + 2) =
            P17846984249905795024.a (n + 1) +
              P17846984249905795024.f1 (n + 2) := h2
        rw [h2', h1]
      rw [ha2]
      have hp := hpair n
      linarith
