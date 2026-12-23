import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{p}[n, C(2, #)]+3]` -/
theorem A047280.P989523318310718382.correct : A047280.P989523318310718382.Spec := by
  intro n
  have hmem2 : ∀ j : ℕ, (2 ∈ Nat.primeFactors j) ↔ (2 ∣ j ∧ j ≠ 0) := by
    intro j
    rw [Nat.mem_primeFactors]
    constructor
    · intro h
      exact ⟨h.2.1, h.2.2⟩
    · intro h
      exact ⟨Nat.prime_two, h.1, h.2⟩
  have hsumPrime : ∀ j : ℕ, (∑ p ∈ Nat.primeFactors j, Nat.choose 2 p) = if 2 ∈ Nat.primeFactors j then 1 else 0 := by
    intro j
    by_cases h2 : 2 ∈ Nat.primeFactors j
    · rw [if_pos h2]
      have hsingle : (∑ p ∈ Nat.primeFactors j, Nat.choose 2 p) = Nat.choose 2 2 :=
        Finset.sum_eq_single 2
          (by
            intro b hb hbne
            have hbprime := (Nat.mem_primeFactors.mp hb).1
            have hbgt : 2 < b := by
              have hge := hbprime.two_le
              omega
            exact Nat.choose_eq_zero_of_lt hbgt)
          (by
            intro hnot
            exact absurd h2 hnot)
      rw [hsingle]
      decide
    · rw [if_neg h2]
      apply Finset.sum_eq_zero
      intro p hp
      have hpprime := (Nat.mem_primeFactors.mp hp).1
      have hpne : p ≠ 2 := fun he => h2 (he ▸ hp)
      have hpgt : 2 < p := by
        have hge := hpprime.two_le
        omega
      exact Nat.choose_eq_zero_of_lt hpgt
  have hf1mem : ∀ j : ℕ, P989523318310718382.f1 j = 3 + (if 2 ∈ Nat.primeFactors j then 1 else 0) := by
    intro j
    have hexp : P989523318310718382.f1 j = (∑ p ∈ Nat.primeFactors j, Nat.choose 2 p) + 3 := by
      simp [P989523318310718382.f1, P989523318310718382.f2]
    rw [hexp, hsumPrime j, add_comm]
  have hf1dvd : ∀ j : ℕ, j ≠ 0 → P989523318310718382.f1 j = 3 + (if 2 ∣ j then 1 else 0) := by
    intro j hj
    rw [hf1mem j]
    by_cases hd : 2 ∣ j
    · have hm : 2 ∈ Nat.primeFactors j := (hmem2 j).mpr ⟨hd, hj⟩
      rw [if_pos hm, if_pos hd]
    · have hm : ¬ 2 ∈ Nat.primeFactors j := by
        intro h
        exact hd ((hmem2 j).mp h).1
      rw [if_neg hm, if_neg hd]
  have hf1pair : ∀ m : ℕ, P989523318310718382.f1 (m + 2) + P989523318310718382.f1 (m + 1) = 7 := by
    intro m
    rw [hf1dvd (m + 2) (by omega), hf1dvd (m + 1) (by omega)]
    by_cases h : 2 ∣ m + 1
    · have h2 : ¬ 2 ∣ m + 2 := by omega
      simp [h, h2]
    · have h2 : 2 ∣ m + 2 := by omega
      simp [h, h2]
  have hf10 : P989523318310718382.f1 0 = 3 := by
    rw [hf1mem 0]
    have hm : ¬ 2 ∈ Nat.primeFactors 0 := by
      rw [hmem2 0]
      simp
    rw [if_neg hm]
  have ha0 : P989523318310718382.a 0 = 3 := by
    simp [P989523318310718382.a, hf10]
  have ha_succ : ∀ n : ℕ, P989523318310718382.a (n + 1) = P989523318310718382.a n + P989523318310718382.f1 (n + 1) := by
    intro n
    simp [P989523318310718382.a, Finset.sum_range_succ]
  have ha_add2 : ∀ m : ℕ, P989523318310718382.a (m + 2) = P989523318310718382.a m + 7 := by
    intro m
    have h1 := ha_succ (m + 1)
    have h2 := ha_succ m
    have hp : P989523318310718382.f1 (m + 1 + 1) + P989523318310718382.f1 (m + 1) = 7 := hf1pair m
    show P989523318310718382.a (m + 1 + 1) = P989523318310718382.a m + 7
    omega
  have hb0 : A047280.P12146941231578351570.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (show (0 : ℕ) < [(3 : ℤ)].length by simp)
    simpa [A047280.P12146941231578351570.a] using h
  have hbrec : ∀ n : ℕ, 1 ≤ n → A047280.P12146941231578351570.a n = (7 * (n + 1) : ℤ) - A047280.P12146941231578351570.a (n - 1) - 5 := by
    intro n hn
    have hlen : [(3 : ℤ)].length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) hlen
    dsimp only at h
    rw [if_pos (show n - 1 < n by omega)] at h
    simpa [A047280.P12146941231578351570.a] using h
  have mainpair : ∀ n : ℕ, ((P989523318310718382.a n : ℕ) : ℤ) = A047280.P12146941231578351570.a n ∧ ((P989523318310718382.a (n + 1) : ℕ) : ℤ) = A047280.P12146941231578351570.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [ha0, hb0]
      · have hf11 : P989523318310718382.f1 1 = 3 := by
          rw [hf1dvd 1 (by norm_num)]
          norm_num
        have ha1 : P989523318310718382.a 1 = 6 := by
          have h := ha_succ 0
          simpa [ha0, hf11] using h
        have hb1 : A047280.P12146941231578351570.a 1 = 6 := by
          have h := hbrec 1 (by omega)
          simpa [hb0] using h
        simp [ha1, hb1]
    | succ n ih =>
      obtain ⟨ihn, ihn1⟩ := ih
      refine ⟨ihn1, ?_⟩
      show ((P989523318310718382.a (n + 2) : ℕ) : ℤ) = A047280.P12146941231578351570.a (n + 2)
      have ha2nat := ha_add2 n
      have ha2 : ((P989523318310718382.a (n + 2) : ℕ) : ℤ) = ((P989523318310718382.a n : ℕ) : ℤ) + 7 := by
        exact_mod_cast ha2nat
      have hbA := hbrec (n + 2) (by omega)
      have hbB := hbrec (n + 1) (by omega)
      simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at hbA hbB
      push_cast at hbA hbB
      linarith
  have hmain := (mainpair n).1
  simpa [A047280] using hmain
