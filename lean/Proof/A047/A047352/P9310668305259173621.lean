import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[C(2, n%7)+n]` -/
theorem A047352.P9310668305259173621.correct : A047352.P9310668305259173621.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P9310668305259173621.f1 j = Nat.choose 2 (j % 7) + j := by
    intro j
    simp only [P9310668305259173621.f1, SequenceMachineLib.memo_apply]
  have hc0 : Nat.choose 2 0 = 1 := by decide
  have hc1 : Nat.choose 2 1 = 2 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc3 : Nat.choose 2 3 = 0 := by decide
  have hc4 : Nat.choose 2 4 = 0 := by decide
  have hc5 : Nat.choose 2 5 = 0 := by decide
  have hc6 : Nat.choose 2 6 = 0 := by decide
  have hf_mod : ∀ j : ℕ, (P9310668305259173621.f1 j) % 7 = 1 ∨ (P9310668305259173621.f1 j) % 7 = 3 ∨ (P9310668305259173621.f1 j) % 7 = 4 ∨ (P9310668305259173621.f1 j) % 7 = 5 ∨ (P9310668305259173621.f1 j) % 7 = 6 := by
    intro j
    have hr : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
      have hlt := Nat.mod_lt j (show 0 < 7 by norm_num)
      omega
    have hf := hf1 j
    rcases hr with h | h | h | h | h | h | h
    · rw [h, hc0] at hf
      left
      omega
    · rw [h, hc1] at hf
      right
      left
      omega
    · rw [h, hc2] at hf
      right
      left
      omega
    · rw [h, hc3] at hf
      right
      left
      omega
    · rw [h, hc4] at hf
      right
      right
      left
      omega
    · rw [h, hc5] at hf
      right
      right
      right
      left
      omega
    · rw [h, hc6] at hf
      right
      right
      right
      right
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, P9310668305259173621.f1 j ≠ x) ↔ x % 7 = 0 ∨ x % 7 = 2 := by
    intro x
    constructor
    · intro h
      by_cases h0 : x % 7 = 0
      · exact Or.inl h0
      by_cases h2 : x % 7 = 2
      · exact Or.inr h2
      exfalso
      have hx : x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hx with hx | hx | hx | hx | hx
      · apply h (x - 1)
        have hm : (x - 1) % 7 = 0 := by omega
        rw [hf1 (x - 1), hm, hc0]
        omega
      · apply h x
        rw [hf1 x, hx, hc3]
        omega
      · apply h x
        rw [hf1 x, hx, hc4]
        omega
      · apply h x
        rw [hf1 x, hx, hc5]
        omega
      · apply h x
        rw [hf1 x, hx, hc6]
        omega
    · intro hx j hj
      have hm := hf_mod j
      rw [hj] at hm
      rcases hx with hx | hx <;> rcases hm with hm | hm | hm | hm | hm <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P9310668305259173621.f1 j ≠ x) m = 2 * (m / 7) + (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      have hr : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
        have hlt := Nat.mod_lt m (show 0 < 7 by norm_num)
        omega
      rcases hr with h | h | h | h | h | h | h
      · have hp : ∀ j, P9310668305259173621.f1 j ≠ m := (hp_iff m).mpr (Or.inl h)
        have e1 : (m + 1) % 7 = 1 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 0 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 1 := by simp [e1]
        rw [if_pos hp, g1, g2, e2] <;> omega
      · have hp : ¬ ∀ j, P9310668305259173621.f1 j ≠ m := by
          intro hp0
          have hx := (hp_iff m).mp hp0
          omega
        have e1 : (m + 1) % 7 = 2 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 1 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 1 := by simp [e1]
        rw [if_neg hp, g1, g2, e2] <;> omega
      · have hp : ∀ j, P9310668305259173621.f1 j ≠ m := (hp_iff m).mpr (Or.inr h)
        have e1 : (m + 1) % 7 = 3 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 1 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 2 := by simp [e1]
        rw [if_pos hp, g1, g2, e2] <;> omega
      · have hp : ¬ ∀ j, P9310668305259173621.f1 j ≠ m := by
          intro hp0
          have hx := (hp_iff m).mp hp0
          omega
        have e1 : (m + 1) % 7 = 4 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 2 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 2 := by simp [e1]
        rw [if_neg hp, g1, g2, e2] <;> omega
      · have hp : ¬ ∀ j, P9310668305259173621.f1 j ≠ m := by
          intro hp0
          have hx := (hp_iff m).mp hp0
          omega
        have e1 : (m + 1) % 7 = 5 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 2 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 2 := by simp [e1]
        rw [if_neg hp, g1, g2, e2] <;> omega
      · have hp : ¬ ∀ j, P9310668305259173621.f1 j ≠ m := by
          intro hp0
          have hx := (hp_iff m).mp hp0
          omega
        have e1 : (m + 1) % 7 = 6 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 2 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 2 := by simp [e1]
        rw [if_neg hp, g1, g2, e2] <;> omega
      · have hp : ¬ ∀ j, P9310668305259173621.f1 j ≠ m := by
          intro hp0
          have hx := (hp_iff m).mp hp0
          omega
        have e1 : (m + 1) % 7 = 0 := by omega
        have e2 : (m + 1) / 7 = m / 7 + 1 := by omega
        have g1 : (if m % 7 = 0 then 0 else if m % 7 ≤ 2 then 1 else 2) = 2 := by simp [h]
        have g2 : (if (m + 1) % 7 = 0 then 0 else if (m + 1) % 7 ≤ 2 then 1 else 2) = 0 := by simp [e1]
        rw [if_neg hp, g1, g2, e2] <;> omega
  have hn2lt : n % 2 < 2 := Nat.mod_lt n (show 0 < 2 by norm_num)
  have hcdiv : (7 * (n / 2) + 2 * (n % 2)) / 7 = n / 2 := by omega
  have hcmod : (7 * (n / 2) + 2 * (n % 2)) % 7 = 2 * (n % 2) := by omega
  have hpC : ∀ j, P9310668305259173621.f1 j ≠ 7 * (n / 2) + 2 * (n % 2) := by
    apply (hp_iff _).mpr
    rw [hcmod]
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hpar | hpar
    · left
      omega
    · right
      omega
  have hcountC : Nat.count (fun x => ∀ j, P9310668305259173621.f1 j ≠ x) (7 * (n / 2) + 2 * (n % 2)) = n := by
    rw [hcount, hcdiv, hcmod]
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hpar | hpar
    · have hg : (if 2 * (n % 2) = 0 then 0 else if 2 * (n % 2) ≤ 2 then 1 else 2) = 0 := by simp [hpar]
      rw [hg]; omega
    · have hg : (if 2 * (n % 2) = 0 then 0 else if 2 * (n % 2) ≤ 2 then 1 else 2) = 1 := by simp [hpar]
      rw [hg]; omega
  have hnth : Nat.nth (fun x => ∀ j, P9310668305259173621.f1 j ≠ x) n = 7 * (n / 2) + 2 * (n % 2) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P9310668305259173621.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P9310668305259173621.a k = Nat.nth (fun x => ∀ j, P9310668305259173621.f1 j ≠ x) k := by
    intro k
    simp only [P9310668305259173621.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hb0 : P16406665835080388334.a 0 = 0 := by
    show SequenceMachineLib.rec ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) 0 = 0
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) (n := 0) (by simp)
    simpa using h
  have hb_step : ∀ n : ℕ, P16406665835080388334.a (n + 1) = 7 * ((n : ℤ) + 2) - P16406665835080388334.a n - 12 := by
    intro n
    have h := SequenceMachineLib.rec_of_le ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) (n := n + 1) (by simp)
    have h2 : SequenceMachineLib.rec ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) (n + 1) = 7 * (((n + 1 : ℕ) : ℤ) + 1) - SequenceMachineLib.rec ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) n - 12 := by
      simpa using h
    show SequenceMachineLib.rec ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) (n + 1) = 7 * ((n : ℤ) + 2) - SequenceMachineLib.rec ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) n - 12
    rw [h2]
    push_cast
    ring
  have hpair : ∀ k : ℕ, P16406665835080388334.a (2 * k) = 7 * (k : ℤ) ∧ P16406665835080388334.a (2 * k + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hb0]
      · have h1 : P16406665835080388334.a 1 = 2 := by
          have hh := hb_step 0
          simpa [hb0] using hh
        simp [h1]
    | succ k IH =>
      have h1 : P16406665835080388334.a (2 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hb_step (2 * k + 1), IH.2]
        push_cast
        ring
      refine ⟨h1, ?_⟩
      rw [hb_step (2 * (k + 1)), h1]
      push_cast
      ring
  have hB : ∀ m : ℕ, P16406665835080388334.a m = ((7 * (m / 2) + 2 * (m % 2) : ℕ) : ℤ) := by
    intro m
    have hpar : m % 2 = 0 ∨ m % 2 = 1 := by
      have hlt := Nat.mod_lt m (show 0 < 2 by norm_num)
      omega
    rcases hpar with hm | hm
    · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      subst hk
      rw [(hpair k).1]
      have hd : (2 * k) / 2 = k := by omega
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hd, hmod]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      subst hk
      rw [(hpair k).2]
      have hd : (2 * k + 1) / 2 = k := by omega
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [hd, hmod]
      push_cast
      ring
  rw [ha_eq n, hnth]
  show ((7 * (n / 2) + 2 * (n % 2) : ℕ) : ℤ) = P16406665835080388334.a n
  exact (hB n).symm
