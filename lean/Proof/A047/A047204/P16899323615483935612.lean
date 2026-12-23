import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[(n+2)²%5+n-1]` -/
theorem A047204.P16899323615483935612.correct : A047204.P16899323615483935612.Spec := by
  have hf_def : ∀ j, P16899323615483935612.f1 j = (((j + 2) ^ 2 % 5 : ℕ) : ℤ) + ((j : ℤ) - 1) := by
    intro j
    simp only [P16899323615483935612.f1, SequenceMachineLib.memo_apply]
  have hpow : ∀ j, (j + 2) ^ 2 % 5 = (((j + 2) % 5) ^ 2) % 5 := by
    intro j
    simp [pow_two, Nat.mul_mod]
  have hf_upper : ∀ j, P16899323615483935612.f1 j ≤ (j : ℤ) + 3 := by
    intro j
    rw [hf_def j]
    have hlt : (j + 2) ^ 2 % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hle : (((j + 2) ^ 2 % 5 : ℕ) : ℤ) ≤ (4 : ℤ) := by
      exact_mod_cast (show (j + 2) ^ 2 % 5 ≤ 4 by omega)
    linarith
  have hf_mod0 : ∀ j, j % 5 = 0 → P16899323615483935612.f1 j = (j : ℤ) + 3 := by
    intro j hj
    have h2 : (j + 2) % 5 = 2 := by omega
    have hv : (j + 2) ^ 2 % 5 = 4 := by
      rw [hpow j, h2]
      norm_num
    rw [hf_def j, hv]
    push_cast
    ring
  have hf_mod1 : ∀ j, j % 5 = 1 → P16899323615483935612.f1 j = (j : ℤ) + 3 := by
    intro j hj
    have h2 : (j + 2) % 5 = 3 := by omega
    have hv : (j + 2) ^ 2 % 5 = 4 := by
      rw [hpow j, h2]
      norm_num
    rw [hf_def j, hv]
    push_cast
    ring
  have hf_mod2 : ∀ j, j % 5 = 2 → P16899323615483935612.f1 j = (j : ℤ) := by
    intro j hj
    have h2 : (j + 2) % 5 = 4 := by omega
    have hv : (j + 2) ^ 2 % 5 = 1 := by
      rw [hpow j, h2]
      norm_num
    rw [hf_def j, hv]
    push_cast
    ring
  have hf_mod3 : ∀ j, j % 5 = 3 → P16899323615483935612.f1 j = (j : ℤ) - 1 := by
    intro j hj
    have h2 : (j + 2) % 5 = 0 := by omega
    have hv : (j + 2) ^ 2 % 5 = 0 := by
      rw [hpow j, h2]
      norm_num
    rw [hf_def j, hv]
    push_cast
    ring
  have hf_mod4 : ∀ j, j % 5 = 4 → P16899323615483935612.f1 j = (j : ℤ) := by
    intro j hj
    have h2 : (j + 2) % 5 = 1 := by omega
    have hv : (j + 2) ^ 2 % 5 = 1 := by
      rw [hpow j, h2]
      norm_num
    rw [hf_def j, hv]
    push_cast
    ring
  have hrec_iff : ∀ j, (∀ l < j, P16899323615483935612.f1 l < P16899323615483935612.f1 j) ↔ j % 5 = 0 ∨ j % 5 = 1 := by
    intro j
    constructor
    · intro hrec
      by_contra hnot
      rw [not_or] at hnot
      have hjcases : j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
      rcases hjcases with hj | hj | hj
      · have hlt := hrec (j - 1) (by omega)
        rw [hf_mod2 j hj, hf_mod1 (j - 1) (by omega)] at hlt
        have hcast : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        rw [hcast] at hlt
        linarith
      · have hlt := hrec (j - 2) (by omega)
        rw [hf_mod3 j hj, hf_mod1 (j - 2) (by omega)] at hlt
        have hcast : (((j - 2 : ℕ) : ℤ)) = (j : ℤ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ j)]
          norm_num
        rw [hcast] at hlt
        linarith
      · have hlt := hrec (j - 3) (by omega)
        rw [hf_mod4 j hj, hf_mod1 (j - 3) (by omega)] at hlt
        have hcast : (((j - 3 : ℕ) : ℤ)) = (j : ℤ) - 3 := by
          rw [Nat.cast_sub (by omega : 3 ≤ j)]
          norm_num
        rw [hcast] at hlt
        linarith
    · intro hj l hl
      have hfj : P16899323615483935612.f1 j = (j : ℤ) + 3 := by
        rcases hj with hj | hj
        · exact hf_mod0 j hj
        · exact hf_mod1 j hj
      rw [hfj]
      have hub := hf_upper l
      have hltz : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      linarith
  have hcount_formula : ∀ m, Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) m = 2 * (m / 5) + min (m % 5) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hnth_even : ∀ k, Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 1) (2 * k) = 5 * k := by
    intro k
    have hp : (5 * k) % 5 = 0 ∨ (5 * k) % 5 = 1 := Or.inl (by omega)
    have hcount : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * k) = 2 * k := by
      rw [hcount_formula]
      omega
    have h1 : Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 1) (Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * k)) = 5 * k := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount] at h1
    exact h1
  have hnth_odd : ∀ k, Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 1) (2 * k + 1) = 5 * k + 1 := by
    intro k
    have hp : (5 * k + 1) % 5 = 0 ∨ (5 * k + 1) % 5 = 1 := Or.inr (by omega)
    have hcount : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * k + 1) = 2 * k + 1 := by
      rw [hcount_formula]
      omega
    have h1 : Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 1) (Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * k + 1)) = 5 * k + 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount] at h1
    exact h1
  have hfun : (fun j => ∀ l < j, P16899323615483935612.f1 l < P16899323615483935612.f1 j) = (fun j => j % 5 = 0 ∨ j % 5 = 1) := by
    funext j
    exact propext (hrec_iff j)
  have hB0 : P10850442423767892952.a 0 = 3 := by
    have hlt : (0 : ℕ) < ([(3 : ℤ)]).length := by simp
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)] (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) hlt
    simpa [P10850442423767892952.a] using h
  have hBstep : ∀ n, 0 < n → P10850442423767892952.a n = 5 * ((n : ℤ) + 1) - P10850442423767892952.a (n - 1) - 3 := by
    intro n hn
    have hle : ([(3 : ℤ)]).length ≤ n := by
      show 1 ≤ n
      omega
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) hle
    have hlt : n - 1 < n := by omega
    simpa [P10850442423767892952.a, hlt] using h
  have hb_pair : ∀ k, P10850442423767892952.a (2 * k) = 5 * (k : ℤ) + 3 ∧ P10850442423767892952.a (2 * k + 1) = 5 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h1 := hBstep 1 (by norm_num)
        simp [hB0] at h1
        simpa using h1
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h_even : P10850442423767892952.a (2 * (k + 1)) = 5 * (((k + 1 : ℕ)) : ℤ) + 3 := by
        have hs := hBstep (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih2] at hs
        rw [hs]
        push_cast <;> ring
      have h_odd : P10850442423767892952.a (2 * (k + 1) + 1) = 5 * (((k + 1 : ℕ)) : ℤ) + 4 := by
        have hs := hBstep (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, h_even] at hs
        rw [hs]
        push_cast <;> ring
      exact ⟨h_even, h_odd⟩
  have hA : ∀ n, A047204 (n + 1) = P10850442423767892952.a n := by
    intro n
    simp [A047204]
  intro n
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [hk, hA]
    simp only [P16899323615483935612.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_even k]
    rw [hf_mod0 (5 * k) (by omega), (hb_pair k).1]
    push_cast <;> ring
  · rw [hk, hA]
    simp only [P16899323615483935612.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_odd k]
    rw [hf_mod1 (5 * k + 1) (by omega), (hb_pair k).2]
    push_cast <;> ring
