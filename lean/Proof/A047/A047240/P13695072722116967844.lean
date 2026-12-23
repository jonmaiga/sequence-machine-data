import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4^a(∑[n+1]%3)]` with `a(0)=0` -/
theorem A047240.P13695072722116967844.correct : A047240.P13695072722116967844.Spec := by
  intro n
  have hf2 : ∀ j, P13695072722116967844.f2 j = j + 1 := by
    intro j
    simp [P13695072722116967844.f2]
  have hsum_mod : ∀ m, (∑ j ∈ Finset.range (m + 1), P13695072722116967844.f2 j) % 3 =
      if m % 3 = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [hf2]
    | succ m ih =>
        show (∑ j ∈ Finset.range (m + 1 + 1), P13695072722116967844.f2 j) % 3 =
          if (m + 1) % 3 = 0 then 1 else 0
        have hstep : (∑ j ∈ Finset.range (m + 1 + 1), P13695072722116967844.f2 j) =
            (∑ j ∈ Finset.range (m + 1), P13695072722116967844.f2 j) + (m + 2) := by
          rw [Finset.sum_range_succ, hf2 (m + 1)]
        rw [hstep]
        by_cases hm0 : m % 3 = 0
        · have hm1 : ¬ (m + 1) % 3 = 0 := by omega
          simp [hm0, hm1] at ih ⊢
          omega
        · by_cases hm1 : (m + 1) % 3 = 0
          · simp [hm0, hm1] at ih ⊢
            omega
          · simp [hm0, hm1] at ih ⊢
            omega
  have hf0 : P13695072722116967844.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [0]
      (fun n f1 => 4 ^ f1 ((∑ j ∈ Finset.range (n + 1), P13695072722116967844.f2 j) % 3)) 0 (by decide)
    exact h
  have hf_rec : ∀ m, 1 ≤ m → P13695072722116967844.f1 m =
      4 ^ ((fun i => if i < m then P13695072722116967844.f1 i else 0)
        ((∑ j ∈ Finset.range (m + 1), P13695072722116967844.f2 j) % 3)) := by
    intro m hm
    exact @SequenceMachineLib.rec_of_le ℕ _ [0]
      (fun n f1 => 4 ^ f1 ((∑ j ∈ Finset.range (n + 1), P13695072722116967844.f2 j) % 3)) m
      (by simpa using hm)
  have hf1 : P13695072722116967844.f1 1 = 1 := by
    have hk : (∑ j ∈ Finset.range (1 + 1), P13695072722116967844.f2 j) % 3 = 0 := by
      have h := hsum_mod 1
      simpa using h
    rw [hf_rec 1 (by omega), hk]
    simp [hf0]
  have hf_formula : ∀ m, P13695072722116967844.f1 m =
      if m = 0 then 0 else if m % 3 = 0 then 4 else 1 := by
    intro m
    by_cases hm0 : m = 0
    · simp [hm0, hf0]
    · have hm1 : 1 ≤ m := by omega
      rw [hf_rec m hm1, hsum_mod m]
      by_cases hm3 : m % 3 = 0
      · have hlt : 1 < m := by omega
        simp [hm0, hm3, hlt, hf1]
      · have hlt : 0 < m := by omega
        simp [hm0, hm3, hlt, hf0]
  have ha_nat : ∀ m, P13695072722116967844.a m = m + 3 * (m / 3) := by
    intro m
    induction m with
    | zero => simp [P13695072722116967844.a, hf0]
    | succ m ih =>
        show P13695072722116967844.a (m + 1) = m + 1 + 3 * ((m + 1) / 3)
        have ha_succ : P13695072722116967844.a (m + 1) =
            P13695072722116967844.a m + P13695072722116967844.f1 (m + 1) := by
          simp [P13695072722116967844.a, Finset.sum_range_succ]
        have hf_val : P13695072722116967844.f1 (m + 1) =
            if (m + 1) % 3 = 0 then 4 else 1 := by
          rw [hf_formula (m + 1)]
          simp
        calc P13695072722116967844.a (m + 1)
            = P13695072722116967844.a m + P13695072722116967844.f1 (m + 1) := ha_succ
          _ = (m + 3 * (m / 3)) + (if (m + 1) % 3 = 0 then 4 else 1) := by
              rw [ih, hf_val]
          _ = m + 1 + 3 * ((m + 1) / 3) := by
              by_cases h : (m + 1) % 3 = 0 <;> simp [h] <;> omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    set q := n / 3 with hq
    have h1 : 3 * q ≤ n := by omega
    have h2 : n < 3 * q + 3 := by omega
    have h1' : (q : ℚ) ≤ (n : ℚ) / 3 := by
      have hh : (3 : ℚ) * (q : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      linarith
    have h2' : (n : ℚ) / 3 < (q : ℚ) + 1 := by
      have hh : (n : ℚ) < (3 : ℚ) * (q : ℚ) + 3 := by exact_mod_cast h2
      linarith
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast h1'
    · exact_mod_cast h2'
  have htarget : A047240 (n + 1) = (n : ℤ) + 3 * ⌊(n : ℚ) / 3⌋ := rfl
  rw [ha_nat n, htarget, hfloor]
  simp
