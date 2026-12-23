import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3^a(∑[n]²%n)]` with `a(0)=0` -/
theorem A047260.P8082611977054067219.correct : A047260.P8082611977054067219.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P8082611977054067219.f2 j = j := by
    intro j
    simp [P8082611977054067219.f2]
  have hS : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), P8082611977054067219.f2 j = m * (m + 1) / 2 := by
    intro m
    simp only [hf2]
    rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have hf10 : P8082611977054067219.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℕ) (fun n g => 3 ^ g ((∑ j ∈ Finset.range (n + 1), P8082611977054067219.f2 j) ^ 2 % n)) (n := 0) (by decide)
    simpa [P8082611977054067219.f1] using h
  have hk_eq : ∀ m : ℕ, 1 ≤ m → ((m * (m + 1) / 2) ^ 2) % m = if m % 4 = 2 then m / 2 else 0 := by
    intro m hm
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, m = 4 * q := ⟨m / 4, by omega⟩
      have hSeq : m * (m + 1) / 2 = 2 * q * (4 * q + 1) := by
        rw [hq, show (4 * q) * (4 * q + 1) = 2 * (2 * q * (4 * q + 1)) by ring]
        omega
      have hsq : (m * (m + 1) / 2) ^ 2 = m * (q * (4 * q + 1) ^ 2) := by
        rw [hSeq, hq]
        ring
      rw [if_neg (by omega), hsq]
      simp
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, m = 4 * q + 1 := ⟨m / 4, by omega⟩
      have hSeq : m * (m + 1) / 2 = (4 * q + 1) * (2 * q + 1) := by
        rw [hq, show (4 * q + 1) * (4 * q + 1 + 1) = 2 * ((4 * q + 1) * (2 * q + 1)) by ring]
        omega
      have hsq : (m * (m + 1) / 2) ^ 2 = m * (m * (2 * q + 1) ^ 2) := by
        rw [hSeq, hq]
        ring
      rw [if_neg (by omega), hsq]
      simp
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, m = 4 * q + 2 := ⟨m / 4, by omega⟩
      have hSeq : m * (m + 1) / 2 = (2 * q + 1) * (4 * q + 3) := by
        rw [hq, show (4 * q + 2) * (4 * q + 2 + 1) = 2 * ((2 * q + 1) * (4 * q + 3)) by ring]
        omega
      have hsq : (m * (m + 1) / 2) ^ 2 = (2 * q + 1) + m * (16 * q ^ 3 + 32 * q ^ 2 + 21 * q + 4) := by
        rw [hSeq, hq]
        ring
      have hm2 : m / 2 = 2 * q + 1 := by
        rw [hq, show 4 * q + 2 = 2 * (2 * q + 1) by ring]
        omega
      rw [if_pos h, hsq, hm2, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, m = 4 * q + 3 := ⟨m / 4, by omega⟩
      have hSeq : m * (m + 1) / 2 = (4 * q + 3) * (2 * q + 2) := by
        rw [hq, show (4 * q + 3) * (4 * q + 3 + 1) = 2 * ((4 * q + 3) * (2 * q + 2)) by ring]
        omega
      have hsq : (m * (m + 1) / 2) ^ 2 = m * (m * (2 * q + 2) ^ 2) := by
        rw [hSeq, hq]
        ring
      rw [if_neg (by omega), hsq]
      simp
  have hf1_eq : ∀ m : ℕ, P8082611977054067219.f1 m = if m = 0 then 0 else if m % 4 = 2 then 3 else 1 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm0 : m = 0
    · subst hm0
      simp [hf10]
    · have hm1 : 1 ≤ m := by omega
      have hklt : ((m * (m + 1) / 2) ^ 2) % m < m := Nat.mod_lt _ (by omega)
      have hstep : P8082611977054067219.f1 m = 3 ^ P8082611977054067219.f1 (((m * (m + 1) / 2) ^ 2) % m) := by
        have hlen : ([0] : List ℕ).length ≤ m := by
          simp
          omega
        have hrec := SequenceMachineLib.rec_of_le ([0] : List ℕ) (fun n g => 3 ^ g ((∑ j ∈ Finset.range (n + 1), P8082611977054067219.f2 j) ^ 2 % n)) (n := m) hlen
        simpa [P8082611977054067219.f1, hS m, hklt] using hrec
      by_cases hmod2 : m % 4 = 2
      · have hlt : m / 2 < m := by omega
        have hih := ih (m / 2) hlt
        have h1 : m / 2 ≠ 0 := by omega
        have h2 : (m / 2) % 4 ≠ 2 := by omega
        rw [hstep, hk_eq m hm1, if_pos hmod2, hih]
        simp [hm0, hmod2, h1, h2]
      · rw [hstep, hk_eq m hm1, if_neg hmod2]
        have h0 := ih 0 (by omega)
        rw [h0]
        simp [hm0, hmod2]
  have hb0 : P13222535487743843889.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb1 : P13222535487743843889.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb2 : P13222535487743843889.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb3 : P13222535487743843889.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb_step : ∀ m : ℕ, 4 ≤ m → P13222535487743843889.a m = P13222535487743843889.a (m - 4) + 6 := by
    intro m hm
    have hlen : ([0, 1, 4, 5] : List ℕ).length ≤ m := by
      simp
      omega
    have hrec := SequenceMachineLib.rec_of_le ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := m) hlen
    have hlt : m - 4 < m := by omega
    simpa [P13222535487743843889.a, hlt] using hrec
  have hfour : ∀ t : ℕ, P8082611977054067219.f1 (t + 1) + P8082611977054067219.f1 (t + 2) + P8082611977054067219.f1 (t + 3) + P8082611977054067219.f1 (t + 4) = 6 := by
    intro t
    have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rw [hf1_eq (t + 1), hf1_eq (t + 2), hf1_eq (t + 3), hf1_eq (t + 4)]
    have n1 : t + 1 ≠ 0 := by omega
    have n2 : t + 2 ≠ 0 := by omega
    have n3 : t + 3 ≠ 0 := by omega
    have n4 : t + 4 ≠ 0 := by omega
    rcases ht with h | h | h | h
    · have a1 : (t + 1) % 4 = 1 := by omega
      have a2 : (t + 2) % 4 = 2 := by omega
      have a3 : (t + 3) % 4 = 3 := by omega
      have a4 : (t + 4) % 4 = 0 := by omega
      simp [n1, n2, n3, n4, a1, a2, a3, a4]
    · have a1 : (t + 1) % 4 = 2 := by omega
      have a2 : (t + 2) % 4 = 3 := by omega
      have a3 : (t + 3) % 4 = 0 := by omega
      have a4 : (t + 4) % 4 = 1 := by omega
      simp [n1, n2, n3, n4, a1, a2, a3, a4]
    · have a1 : (t + 1) % 4 = 3 := by omega
      have a2 : (t + 2) % 4 = 0 := by omega
      have a3 : (t + 3) % 4 = 1 := by omega
      have a4 : (t + 4) % 4 = 2 := by omega
      simp [n1, n2, n3, n4, a1, a2, a3, a4]
    · have a1 : (t + 1) % 4 = 0 := by omega
      have a2 : (t + 2) % 4 = 1 := by omega
      have a3 : (t + 3) % 4 = 2 := by omega
      have a4 : (t + 4) % 4 = 3 := by omega
      simp [n1, n2, n3, n4, a1, a2, a3, a4]
  have hsum_eq : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P8082611977054067219.f1 j) = P13222535487743843889.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm4 : m < 4
    · interval_cases m <;> simp [Finset.sum_range_succ, hf1_eq, hb0, hb1, hb2, hb3]
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t + 4 := ⟨m - 4, by omega⟩
      have hih := ih t (by omega)
      have hstepb : P13222535487743843889.a (t + 4) = P13222535487743843889.a t + 6 := by
        have h := hb_step (t + 4) (by omega)
        have hsub : t + 4 - 4 = t := by omega
        rw [hsub] at h
        exact h
      rw [hstepb, ← hih]
      show (∑ j ∈ Finset.range (t + 1 + 1 + 1 + 1 + 1), P8082611977054067219.f1 j)
          = (∑ j ∈ Finset.range (t + 1), P8082611977054067219.f1 j) + 6
      conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      show (∑ j ∈ Finset.range (t + 1), P8082611977054067219.f1 j) + P8082611977054067219.f1 (t + 1) + P8082611977054067219.f1 (t + 2) + P8082611977054067219.f1 (t + 3) + P8082611977054067219.f1 (t + 4)
          = (∑ j ∈ Finset.range (t + 1), P8082611977054067219.f1 j) + 6
      have h4 := hfour t
      omega
  have ha : P8082611977054067219.a n = ∑ j ∈ Finset.range (n + 1), P8082611977054067219.f1 j := by
    simp [P8082611977054067219.a]
  have htarget : A047260 (n + 1) = (P13222535487743843889.a n : ℤ) := by
    simp [A047260]
  rw [ha, htarget, hsum_eq n]
