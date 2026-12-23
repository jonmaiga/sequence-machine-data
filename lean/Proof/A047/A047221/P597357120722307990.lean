import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n^3)]-2` -/
theorem A047221.P597357120722307990.correct : A047221.P597357120722307990.Spec := by
  intro n
  have hf_even : ∀ j : ℕ, Even j → P597357120722307990.f1 j = 4 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hdiv : 4 ∣ j ^ 3 := by
      rw [hk]
      use 2 * k ^ 3
      ring
    simp only [P597357120722307990.f1, SequenceMachineLib.memo_apply]
    exact Nat.dvd_antisymm (Nat.gcd_dvd_left 4 (j ^ 3)) (Nat.dvd_gcd dvd_rfl hdiv)
  have hf_odd : ∀ j : ℕ, ¬Even j → P597357120722307990.f1 j = 1 := by
    intro j hj
    have hnot2 : ¬ 2 ∣ j := by
      intro hd
      obtain ⟨k, hk⟩ := hd
      apply hj
      exact ⟨k, by omega⟩
    have hcop2 : Nat.Coprime 2 j := (Nat.prime_two.coprime_iff_not_dvd).mpr hnot2
    have hcop4 : Nat.Coprime 4 j := by
      have h : Nat.Coprime (2 ^ 2) j :=
        (Nat.coprime_pow_left_iff (show 0 < 2 by norm_num) 2 j).mpr hcop2
      simpa using h
    have hcop : Nat.Coprime 4 (j ^ 3) :=
      (Nat.coprime_pow_right_iff (show 0 < 3 by norm_num) 4 j).mpr hcop4
    simp only [P597357120722307990.f1, SequenceMachineLib.memo_apply]
    exact hcop
  have hf_pair : ∀ k : ℕ,
      P597357120722307990.f1 k + P597357120722307990.f1 (k + 1) = 5 := by
    intro k
    by_cases hk : Even k
    · have hk1 : ¬Even (k + 1) := by
        intro he
        obtain ⟨a, ha⟩ := hk
        obtain ⟨b, hb⟩ := he
        omega
      rw [hf_even k hk, hf_odd (k + 1) hk1]
    · have hk1 : Even (k + 1) := by
        rcases Nat.even_or_odd k with he | ho
        · exact absurd he hk
        · obtain ⟨a, ha⟩ := ho
          exact ⟨a + 1, by omega⟩
      rw [hf_odd k hk, hf_even (k + 1) hk1]
  have hf0 : P597357120722307990.f1 0 = 4 := hf_even 0 ⟨0, rfl⟩
  have hf1val : P597357120722307990.f1 1 = 1 := by
    apply hf_odd
    intro he
    obtain ⟨k, hk⟩ := he
    omega
  have ha_succ : ∀ k : ℕ, P597357120722307990.a (k + 1) =
      P597357120722307990.a k + (P597357120722307990.f1 (k + 1) : ℤ) := by
    intro k
    simp only [P597357120722307990.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P597357120722307990.a 0 = 2 := by
    simp [P597357120722307990.a, hf0]
  have ha1 : P597357120722307990.a 1 = 3 := by
    simpa [ha0, hf1val] using ha_succ 0
  have hb0 : P6161046790502155535.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2]
      (fun n a => (5 * n : ℤ) - a (n - 1)) (n := 0) (by decide)
    simpa [P6161046790502155535.a] using h
  have hbsucc : ∀ k : ℕ, P6161046790502155535.a (k + 1) =
      5 * ((k + 1 : ℕ) : ℤ) - P6161046790502155535.a k := by
    intro k
    have h := SequenceMachineLib.rec_of_le [2]
      (fun n a => (5 * n : ℤ) - a (n - 1)) (n := k + 1) (Nat.le_add_left 1 k)
    simpa [P6161046790502155535.a, show k < k + 1 by omega] using h
  have hb1 : P6161046790502155535.a 1 = 3 := by
    simpa [hb0] using hbsucc 0
  have hmain : ∀ n : ℕ, P597357120722307990.a n = P6161046790502155535.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        rw [ha0, hb0]
      · by_cases hn1 : n = 1
        · subst hn1
          rw [ha1, hb1]
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 + 1 := ⟨n - 2, by omega⟩
          have ih_m : P597357120722307990.a m = P6161046790502155535.a m :=
            ih m (by omega)
          have hb_m2 : P6161046790502155535.a (m + 1 + 1) =
              P6161046790502155535.a m + 5 := by
            rw [hbsucc (m + 1), hbsucc m]
            push_cast
            ring
          have ha_m2 : P597357120722307990.a (m + 1 + 1) =
              P597357120722307990.a m + 5 := by
            rw [ha_succ (m + 1), ha_succ m]
            have hpc : (P597357120722307990.f1 (m + 1) : ℤ) +
                (P597357120722307990.f1 (m + 1 + 1) : ℤ) = 5 := by
              exact_mod_cast hf_pair (m + 1)
            linarith
          rw [ha_m2, hb_m2, ih_m]
  simp only [A047221, Nat.add_sub_cancel]
  exact hmain n
