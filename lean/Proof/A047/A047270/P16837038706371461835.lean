import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2*gcd(2, n)]-1` -/
theorem A047270.P16837038706371461835.correct : A047270.P16837038706371461835.Spec := by
  intro n
  have hf_even : ∀ k : ℕ, P16837038706371461835.f1 (2 * k) = 4 := by
    intro k
    have hgcd : Nat.gcd 2 (2 * k) = 2 := by
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left 2 (2 * k)
      · exact Nat.dvd_gcd (dvd_refl 2) ⟨k, by ring⟩
    simp [P16837038706371461835.f1, hgcd]
  have hf_odd : ∀ k : ℕ, P16837038706371461835.f1 (2 * k + 1) = 2 := by
    intro k
    have hgcd : Nat.gcd 2 (2 * k + 1) = 1 := by
      have hdvd := Nat.gcd_dvd_left 2 (2 * k + 1)
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
      · exact h
      · exfalso
        have hdvd2 := Nat.gcd_dvd_right 2 (2 * k + 1)
        rw [h] at hdvd2
        obtain ⟨c, hc⟩ := hdvd2
        omega
    simp [P16837038706371461835.f1, hgcd]
  have hf_pair : ∀ m : ℕ, P16837038706371461835.f1 m + P16837038706371461835.f1 (m + 1) = 6 := by
    intro m
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨k, hk⟩ := hm
      have hm2 : m = 2 * k := by omega
      have hm2' : m + 1 = 2 * k + 1 := by omega
      rw [hm2', hm2, hf_even k, hf_odd k]
    · obtain ⟨k, hk⟩ := hm
      have hm1 : m + 1 = 2 * (k + 1) := by omega
      rw [hm1, hk, hf_odd k, hf_even (k + 1)]
  have hR0 : A047270.P15727693448876190263.a 0 = 3 := by
    have hlen : (0 : ℕ) < [3, 5].length := by simp
    have h := SequenceMachineLib.rec_of_lt [3, 5] (fun n a => a (n - 2) + 6) hlen
    simpa [A047270.P15727693448876190263.a] using h
  have hR1 : A047270.P15727693448876190263.a 1 = 5 := by
    have hlen : (1 : ℕ) < [3, 5].length := by simp
    have h := SequenceMachineLib.rec_of_lt [3, 5] (fun n a => a (n - 2) + 6) hlen
    simpa [A047270.P15727693448876190263.a] using h
  have hRstep : ∀ t : ℕ, A047270.P15727693448876190263.a (t + 2) = A047270.P15727693448876190263.a t + 6 := by
    intro t
    have hlen : [3, 5].length ≤ t + 2 := by
      show 2 ≤ t + 2
      omega
    have h := SequenceMachineLib.rec_of_le [3, 5] (fun n a => a (n - 2) + 6) hlen
    simpa [A047270.P15727693448876190263.a] using h
  have hLstep : ∀ t : ℕ, P16837038706371461835.a (t + 2) = P16837038706371461835.a t + 6 := by
    intro t
    have hpair : P16837038706371461835.f1 (t + 1) + P16837038706371461835.f1 (t + 1 + 1) = 6 := hf_pair (t + 1)
    have hsum : (∑ j ∈ Finset.range (t + 2 + 1), P16837038706371461835.f1 j) = (∑ j ∈ Finset.range (t + 1), P16837038706371461835.f1 j) + P16837038706371461835.f1 (t + 1) + P16837038706371461835.f1 (t + 1 + 1) := by
      have hr : t + 2 + 1 = (t + 1) + 1 + 1 := by ring
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [P16837038706371461835.a, SequenceMachineLib.memo_apply, hsum]
    push_cast
    have hpair' : (P16837038706371461835.f1 (t + 1) : ℤ) + (P16837038706371461835.f1 (t + 1 + 1) : ℤ) = 6 := by exact_mod_cast hpair
    linarith
  have key : ∀ n : ℕ, P16837038706371461835.a n = A047270 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · have hf0 : P16837038706371461835.f1 0 = 4 := by simpa using hf_even 0
          have ha0 : P16837038706371461835.a 0 = (3 : ℤ) := by
            simp only [P16837038706371461835.a, SequenceMachineLib.memo_apply]
            rw [Finset.sum_range_succ]
            simp only [Finset.sum_range_zero, zero_add, hf0]
            norm_num
          simpa [A047270, hR0] using ha0
        · have hf0 : P16837038706371461835.f1 0 = 4 := by simpa using hf_even 0
          have hf1 : P16837038706371461835.f1 1 = 2 := by simpa using hf_odd 0
          have ha1 : P16837038706371461835.a 1 = (5 : ℤ) := by
            simp only [P16837038706371461835.a, SequenceMachineLib.memo_apply]
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            simp only [Finset.sum_range_zero, zero_add, hf0, hf1]
            norm_num
          simpa [A047270, hR1] using ha1
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 2 := ⟨n - 2, by omega⟩
        have ih_t := ih t (by omega)
        have ih' : P16837038706371461835.a t = (A047270.P15727693448876190263.a t : ℤ) := by
          simpa [A047270] using ih_t
        simp only [A047270, Nat.add_sub_cancel]
        rw [hLstep t, ih', hRstep t]
        push_cast
        ring
  exact key n
