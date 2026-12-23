import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-gcd(2, n)]-2` -/
theorem A047218.P15047445393127759189.correct : A047218.P15047445393127759189.Spec := by
  intro n
  have hgcd_even : ∀ k : ℕ, Even k → Nat.gcd 2 k = 2 := by
    intro k hk
    obtain ⟨t, ht⟩ := hk
    have hk2 : 2 ∣ k := ⟨t, by omega⟩
    exact Nat.dvd_antisymm (Nat.gcd_dvd_left 2 k) (Nat.dvd_gcd dvd_rfl hk2)
  have hgcd_odd : ∀ k : ℕ, Odd k → Nat.gcd 2 k = 1 := by
    intro k hk
    obtain ⟨t, ht⟩ := hk
    have hndvd : ¬ (2 ∣ k) := by
      intro hd
      obtain ⟨s, hs⟩ := hd
      omega
    have hdvd : Nat.gcd 2 k ∣ 2 := Nat.gcd_dvd_left 2 k
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact h
    · exfalso
      apply hndvd
      rw [← h]
      exact Nat.gcd_dvd_right 2 k
  have hpair : ∀ m : ℕ, P15047445393127759189.f1 (m + 1) + P15047445393127759189.f1 (m + 2) = 5 := by
    intro m
    have hf : ∀ j : ℕ, P15047445393127759189.f1 j = 4 - (Nat.gcd 2 j : ℤ) := by
      intro j
      simp [P15047445393127759189.f1]
    rw [hf (m + 1), hf (m + 2)]
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨t, ht⟩ := hm
      have h1 : Odd (m + 1) := ⟨t, by omega⟩
      have h2 : Even (m + 2) := ⟨t + 1, by omega⟩
      rw [hgcd_odd _ h1, hgcd_even _ h2]
      norm_num
    · obtain ⟨t, ht⟩ := hm
      have h1 : Even (m + 1) := ⟨t + 1, by omega⟩
      have h2 : Odd (m + 2) := ⟨t + 1, by omega⟩
      rw [hgcd_even _ h1, hgcd_odd _ h2]
      norm_num
  have key : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P15047445393127759189.f1 j) =
      ⌊5 * ((n : ℚ) + 1) / 2⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | m
      · norm_num [P15047445393127759189.f1, Finset.sum_range_succ]
      · norm_num [P15047445393127759189.f1, Finset.sum_range_succ]
      · have ihm := ih m (by omega)
        have hfloor : ⌊5 * ((m : ℚ) + 1 + 1 + 1) / 2⌋ = ⌊5 * ((m : ℚ) + 1) / 2⌋ + 5 := by
          have heq : (5 * ((m : ℚ) + 1 + 1 + 1) / 2 : ℚ) =
              (5 * ((m : ℚ) + 1) / 2 : ℚ) + ((5 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [heq, Int.floor_add_intCast]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ihm]
        push_cast
        rw [hfloor]
        have hp := hpair m
        omega
  simp only [P15047445393127759189.a, A047218,
    A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [key n]
