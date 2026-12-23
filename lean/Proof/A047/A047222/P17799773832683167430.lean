import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val((2*n)²+1, 5)]` -/
theorem A047222.P17799773832683167430.correct : A047222.P17799773832683167430.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation ((2 * j) ^ 2 + 1) 5 = 0 ↔ ¬ 5 ∣ ((2 * j) ^ 2 + 1) := by
    intro j
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _ hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hdvd_of : ∀ j : ℕ, j % 5 = 1 ∨ j % 5 = 4 → 5 ∣ ((2 * j) ^ 2 + 1) := by
    intro j hr
    rcases hr with hr | hr
    · obtain ⟨k, hk⟩ : ∃ k, j = 5 * k + 1 := ⟨j / 5, by omega⟩
      exact ⟨20 * k ^ 2 + 8 * k + 1, by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, j = 5 * k + 4 := ⟨j / 5, by omega⟩
      exact ⟨20 * k ^ 2 + 32 * k + 13, by rw [hk]; ring⟩
  have hnotdvd_of : ∀ j : ℕ, j % 5 ≠ 1 → j % 5 ≠ 4 → ¬ 5 ∣ ((2 * j) ^ 2 + 1) := by
    intro j h1 h4 hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hcases with hr | hr | hr | hr | hr
    · obtain ⟨k, hk⟩ : ∃ k, j = 5 * k := ⟨j / 5, by omega⟩
      rw [hk] at hc
      ring_nf at hc
      omega
    · exact h1 hr
    · obtain ⟨k, hk⟩ : ∃ k, j = 5 * k + 2 := ⟨j / 5, by omega⟩
      rw [hk] at hc
      ring_nf at hc
      omega
    · obtain ⟨k, hk⟩ : ∃ k, j = 5 * k + 3 := ⟨j / 5, by omega⟩
      rw [hk] at hc
      ring_nf at hc
      omega
    · exact h4 hr
  have hp_iff : ∀ j : ℕ, P17799773832683167430.f1 j = P17799773832683167430.f2 j ↔ j % 5 ≠ 1 ∧ j % 5 ≠ 4 := by
    intro j
    have hvj := hv j
    simp only [P17799773832683167430.f1, P17799773832683167430.f2, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hndvd : ¬ 5 ∣ ((2 * j) ^ 2 + 1) := hvj.mp h.symm
      constructor
      · intro hr
        exact hndvd (hdvd_of j (Or.inl hr))
      · intro hr
        exact hndvd (hdvd_of j (Or.inr hr))
    · intro hmod
      exact (hvj.mpr (hnotdvd_of j hmod.1 hmod.2)).symm
  have hp_b : ∀ n : ℕ, (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) ((5 * n + 1) / 3) := by
    intro n
    show P17799773832683167430.f1 ((5 * n + 1) / 3) = P17799773832683167430.f2 ((5 * n + 1) / 3)
    rw [hp_iff]
    constructor <;> omega
  have hcount : ∀ n : ℕ, Nat.count (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) ((5 * n + 1) / 3) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : n % 3 = 1
      · have hb : (5 * (n + 1) + 1) / 3 = (5 * n + 1) / 3 + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
      · have hb : (5 * (n + 1) + 1) / 3 = (5 * n + 1) / 3 + 2 := by omega
        have hmid : ¬ (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) ((5 * n + 1) / 3 + 1) := by
          show ¬ P17799773832683167430.f1 ((5 * n + 1) / 3 + 1) = P17799773832683167430.f2 ((5 * n + 1) / 3 + 1)
          rw [hp_iff]
          omega
        have e1 : (5 * n + 1) / 3 + 2 = ((5 * n + 1) / 3 + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) n = (5 * n + 1) / 3 := by
    intro n
    have hnc : Nat.nth (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) (Nat.count (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) ((5 * n + 1) / 3)) = (5 * n + 1) / 3 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have ha' : ∀ n : ℕ, (((5 * n + 1) / 3 : ℕ) : ℤ) = A047222.P6769316524413247814.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [A047222.P6769316524413247814.a, SequenceMachineLib.rec_of_lt] <;> norm_num
      · have h4 : 4 ≤ n := by omega
        have hrec : A047222.P6769316524413247814.a n = A047222.P6769316524413247814.a (n - 1) + A047222.P6769316524413247814.a (n - 3) - A047222.P6769316524413247814.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le (n := n) ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using h4)
          simp only [A047222.P6769316524413247814.a]
          rw [h]
          simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
        rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        have hnat : (5 * n + 1) / 3 + (5 * (n - 4) + 1) / 3 = (5 * (n - 1) + 1) / 3 + (5 * (n - 3) + 1) / 3 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
          have e1 : m + 4 - 4 = m := by omega
          have e2 : m + 4 - 1 = m + 3 := by omega
          have e3 : m + 4 - 3 = m + 1 := by omega
          rw [e1, e2, e3]
          have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hr with hr | hr | hr <;> omega
        have hz : (((5 * n + 1) / 3 : ℕ) : ℤ) + (((5 * (n - 4) + 1) / 3 : ℕ) : ℤ) = (((5 * (n - 1) + 1) / 3 : ℕ) : ℤ) + (((5 * (n - 3) + 1) / 3 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        linarith
  intro n
  have ha : P17799773832683167430.a n = (5 * n + 1) / 3 := by
    have hdef : P17799773832683167430.a n = SequenceMachineLib.nth (fun j => P17799773832683167430.f1 j = P17799773832683167430.f2 j) n := by
      simp [P17799773832683167430.a]
    rw [hdef, hnth n]
  rw [ha]
  have ht := ha' n
  simp only [A047222, Nat.add_sub_cancel]
  exact ht
