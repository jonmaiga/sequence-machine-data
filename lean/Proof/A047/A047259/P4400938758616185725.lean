import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[(n+1)*(n+2)%3]` -/
theorem A047259.P4400938758616185725.correct : A047259.P4400938758616185725.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047259.P4400938758616185725.f1 j = (j + 1) * ((j + 2) % 3) := by
    intro j
    simp only [A047259.P4400938758616185725.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, A047259.P4400938758616185725.f1 j ≠ x) ↔ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      by_cases h1 : x % 6 = 1
      · exact Or.inl h1
      by_cases h4 : x % 6 = 4
      · exact Or.inr (Or.inl h4)
      by_cases h5 : x % 6 = 5
      · exact Or.inr (Or.inr h5)
      by_cases h0 : x % 6 = 0
      · exfalso
        by_cases hk : x / 6 = 0
        · have hx0 : x = 0 := by omega
          apply hx 1
          simp [hf1 1, hx0]
        · apply hx (6 * (x / 6) - 1)
          rw [hf1]
          have hmod : (6 * (x / 6) - 1 + 2) % 3 = 1 := by omega
          rw [hmod]
          omega
      by_cases h2 : x % 6 = 2
      · exfalso
        apply hx (3 * (x / 6))
        rw [hf1]
        have hmod : (3 * (x / 6) + 2) % 3 = 2 := by omega
        rw [hmod]
        omega
      · exfalso
        have h3 : x % 6 = 3 := by omega
        apply hx (6 * (x / 6) + 2)
        rw [hf1]
        have hmod : (6 * (x / 6) + 2 + 2) % 3 = 1 := by omega
        rw [hmod]
        omega
    · intro hx j hj
      rw [hf1 j] at hj
      have hcases : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hcases with h | h | h
      · have hm : (j + 2) % 3 = 2 := by omega
        rw [hm] at hj
        omega
      · have hm : (j + 2) % 3 = 0 := by omega
        rw [hm] at hj
        omega
      · have hm : (j + 2) % 3 = 1 := by omega
        rw [hm] at hj
        omega
  have hp60 : ∀ k : ℕ, ¬ ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * k := by
    intro k hk
    rcases (hp_iff (6 * k)).mp hk with h | h | h <;> omega
  have hp61 : ∀ k : ℕ, ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * k + 1 := by
    intro k
    exact (hp_iff (6 * k + 1)).mpr (Or.inl (by omega))
  have hp62 : ∀ k : ℕ, ¬ ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * k + 2 := by
    intro k hk
    rcases (hp_iff (6 * k + 2)).mp hk with h | h | h <;> omega
  have hp63 : ∀ k : ℕ, ¬ ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * k + 3 := by
    intro k hk
    rcases (hp_iff (6 * k + 3)).mp hk with h | h | h <;> omega
  have hp64 : ∀ k : ℕ, ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * k + 4 := by
    intro k
    exact (hp_iff (6 * k + 4)).mpr (Or.inr (Or.inl (by omega)))
  have hp65 : ∀ k : ℕ, ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * k + 5 := by
    intro k
    exact (hp_iff (6 * k + 5)).mpr (Or.inr (Or.inr (by omega)))
  have hblock : ∀ k : ℕ, Nat.count (fun x => ∀ j, A047259.P4400938758616185725.f1 j ≠ x) (6 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k IH =>
      rw [show 6 * (k + 1) = 6 * k + 6 by ring]
      rw [show 6 * k + 6 = (6 * k + 5) + 1 by ring, Nat.count_succ, if_pos (hp65 k)]
      rw [show 6 * k + 5 = (6 * k + 4) + 1 by ring, Nat.count_succ, if_pos (hp64 k)]
      rw [show 6 * k + 4 = (6 * k + 3) + 1 by ring, Nat.count_succ, if_neg (hp63 k)]
      rw [show 6 * k + 3 = (6 * k + 2) + 1 by ring, Nat.count_succ, if_neg (hp62 k)]
      rw [show 6 * k + 2 = (6 * k + 1) + 1 by ring, Nat.count_succ, if_pos (hp61 k)]
      rw [Nat.count_succ, if_neg (hp60 k), IH]
      omega
  have hb0 : A047259.P9768234234403488961.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := 0) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb1 : A047259.P9768234234403488961.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := 1) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb2 : A047259.P9768234234403488961.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := 2) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb_ge : ∀ m : ℕ, 3 ≤ m → A047259.P9768234234403488961.a m = A047259.P9768234234403488961.a (m - 3) + 6 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (n := m) hm
    have hlt : m - 3 < m := by omega
    simp only [A047259.P9768234234403488961.a]
    rw [h]
    simp [hlt]
  have hb_formula : ∀ n : ℕ, A047259.P9768234234403488961.a n = 6 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 5) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 3
    · interval_cases n <;> simp [hb0, hb1, hb2]
    · have hm : 3 ≤ n := by omega
      rw [hb_ge n hm, IH (n - 3) (by omega)]
      have hdiv : (n - 3) / 3 = n / 3 - 1 := by omega
      have hmod : (n - 3) % 3 = n % 3 := by omega
      rw [hdiv, hmod]
      have hpos : 1 ≤ n / 3 := by omega
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hcases with h0 | h0 | h0 <;> simp [h0] <;> omega
  have hpC : ∀ j, A047259.P4400938758616185725.f1 j ≠ 6 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 5) := by
    by_cases h0 : n % 3 = 0
    · rw [if_pos h0]
      exact (hp_iff (6 * (n / 3) + 1)).mpr (Or.inl (by omega))
    by_cases h1 : n % 3 = 1
    · rw [if_neg h0, if_pos h1]
      exact (hp_iff (6 * (n / 3) + 4)).mpr (Or.inr (Or.inl (by omega)))
    · rw [if_neg h0, if_neg h1]
      exact (hp_iff (6 * (n / 3) + 5)).mpr (Or.inr (Or.inr (by omega)))
  have hcountC : Nat.count (fun x => ∀ j, A047259.P4400938758616185725.f1 j ≠ x) (6 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 5)) = n := by
    by_cases h0 : n % 3 = 0
    · rw [if_pos h0, Nat.count_succ, if_neg (hp60 (n / 3)), hblock (n / 3)]
      omega
    by_cases h1 : n % 3 = 1
    · rw [if_neg h0, if_pos h1]
      rw [show 6 * (n / 3) + 4 = (6 * (n / 3) + 3) + 1 by ring, Nat.count_succ, if_neg (hp63 (n / 3))]
      rw [show 6 * (n / 3) + 3 = (6 * (n / 3) + 2) + 1 by ring, Nat.count_succ, if_neg (hp62 (n / 3))]
      rw [show 6 * (n / 3) + 2 = (6 * (n / 3) + 1) + 1 by ring, Nat.count_succ, if_pos (hp61 (n / 3))]
      rw [Nat.count_succ, if_neg (hp60 (n / 3)), hblock (n / 3)]
      omega
    · rw [if_neg h0, if_neg h1]
      rw [show 6 * (n / 3) + 5 = (6 * (n / 3) + 4) + 1 by ring, Nat.count_succ, if_pos (hp64 (n / 3))]
      rw [show 6 * (n / 3) + 4 = (6 * (n / 3) + 3) + 1 by ring, Nat.count_succ, if_neg (hp63 (n / 3))]
      rw [show 6 * (n / 3) + 3 = (6 * (n / 3) + 2) + 1 by ring, Nat.count_succ, if_neg (hp62 (n / 3))]
      rw [show 6 * (n / 3) + 2 = (6 * (n / 3) + 1) + 1 by ring, Nat.count_succ, if_pos (hp61 (n / 3))]
      rw [Nat.count_succ, if_neg (hp60 (n / 3)), hblock (n / 3)]
      omega
  have hnth : Nat.nth (fun x => ∀ j, A047259.P4400938758616185725.f1 j ≠ x) n = 6 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 5) := by
    have h := Nat.nth_count (p := fun x => ∀ j, A047259.P4400938758616185725.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_nat : A047259.P4400938758616185725.a n = 6 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 5) := by
    simp only [A047259.P4400938758616185725.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047259 (n + 1) = (A047259.P9768234234403488961.a n : ℤ) := by
    simp [A047259]
  rw [ha_nat, hRHS, hb_formula n]
