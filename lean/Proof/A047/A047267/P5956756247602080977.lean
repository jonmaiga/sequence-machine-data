import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n*(n+1)%3+1]` -/
theorem A047267.P5956756247602080977.correct : A047267.P5956756247602080977.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P5956756247602080977.f1 j = j * ((j + 1) % 3) + 1 := by
    intro j
    simp only [P5956756247602080977.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P5956756247602080977.f1 j ≠ x) ↔
      x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro h
      have h3 : x % 3 ≠ 1 := by
        intro hx3
        obtain ⟨k, hk⟩ : ∃ k, x = 3 * k + 1 := ⟨x / 3, by omega⟩
        apply h (3 * k)
        rw [hf1, hk, show (3 * k + 1) % 3 = 1 by omega]
        ring
      have h6 : x % 6 ≠ 3 := by
        intro hx6
        obtain ⟨k, hk⟩ : ∃ k, x = 6 * k + 3 := ⟨x / 6, by omega⟩
        apply h (3 * k + 1)
        rw [hf1, hk, show (3 * k + 1 + 1) % 3 = 2 by omega]
        ring
      omega
    · intro hx j hj
      rw [hf1] at hj
      have hj3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hj3 with hj0 | hj1 | hj2
      · have hm : (j + 1) % 3 = 1 := by omega
        rw [hm] at hj
        rcases hx with hx | hx | hx <;> omega
      · have hm : (j + 1) % 3 = 2 := by omega
        rw [hm] at hj
        rcases hx with hx | hx | hx <;> omega
      · have hm : (j + 1) % 3 = 0 := by omega
        rw [hm] at hj
        rcases hx with hx | hx | hx <;> omega
  have ha_eq : ∀ k : ℕ, P5956756247602080977.a k =
      Nat.nth (fun x => ∀ j, P5956756247602080977.f1 j ≠ x) k := by
    intro k
    simp only [P5956756247602080977.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P5956756247602080977.f1 j ≠ x) m =
        m - (m + 1) / 3 - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hpm : ∀ j, P5956756247602080977.f1 j ≠ m
      · rw [if_pos hpm]
        have hm := (hp_iff m).mp hpm
        rcases hm with hm | hm | hm <;> omega
      · rw [if_neg hpm]
        have hm : ¬ (m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 5) :=
          fun hh => hpm ((hp_iff m).mpr hh)
        push_neg at hm
        omega
  have hpC : ∀ j, P5956756247602080977.f1 j ≠
      (if n % 3 = 2 then 2 * n + 1 else 2 * n) := by
    apply (hp_iff _).mpr
    by_cases hn : n % 3 = 2
    · rw [if_pos hn]
      omega
    · rw [if_neg hn]
      omega
  have hcountC : Nat.count (fun x => ∀ j, P5956756247602080977.f1 j ≠ x)
      (if n % 3 = 2 then 2 * n + 1 else 2 * n) = n := by
    rw [hcount]
    by_cases hn : n % 3 = 2
    · rw [if_pos hn]
      omega
    · rw [if_neg hn]
      omega
  have hnth : Nat.nth (fun x => ∀ j, P5956756247602080977.f1 j ≠ x) n =
      (if n % 3 = 2 then 2 * n + 1 else 2 * n) := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, P5956756247602080977.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hB0 : A047267.P9445888636316524669.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hB1 : A047267.P9445888636316524669.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hB2 : A047267.P9445888636316524669.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hB3 : A047267.P9445888636316524669.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 2, 5, 6] : List ℤ).length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hrec : ∀ m : ℕ, 4 ≤ m →
      A047267.P9445888636316524669.a m =
        A047267.P9445888636316524669.a (m - 1) +
          A047267.P9445888636316524669.a (m - 3) -
          A047267.P9445888636316524669.a (m - 4) := by
    intro m hm
    have hlen : ([0, 2, 5, 6] : List ℤ).length ≤ m := by
      have h4 : ([0, 2, 5, 6] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have hm1 : m - 1 < m := by omega
    have hm3 : m - 3 < m := by omega
    have hm4 : m - 4 < m := by omega
    simpa [A047267.P9445888636316524669.a, hm1, hm3, hm4] using h
  have hB : ∀ m : ℕ, A047267.P9445888636316524669.a m =
      ((if m % 3 = 2 then 2 * m + 1 else 2 * m : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hB0]
          norm_num
        · rw [hB1]
          norm_num
        · rw [hB2]
          norm_num
        · rw [hB3]
          norm_num
      · have hm4 : 4 ≤ m := by omega
        rw [hrec m hm4, IH (m - 1) (by omega), IH (m - 3) (by omega),
          IH (m - 4) (by omega)]
        have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm3 with hcase | hcase | hcase
        · rw [if_neg (show ¬ m % 3 = 2 by omega),
            if_pos (show (m - 1) % 3 = 2 by omega),
            if_neg (show ¬ (m - 3) % 3 = 2 by omega),
            if_pos (show (m - 4) % 3 = 2 by omega)]
          omega
        · rw [if_neg (show ¬ m % 3 = 2 by omega),
            if_neg (show ¬ (m - 1) % 3 = 2 by omega),
            if_neg (show ¬ (m - 3) % 3 = 2 by omega),
            if_neg (show ¬ (m - 4) % 3 = 2 by omega)]
          omega
        · rw [if_pos (show m % 3 = 2 by omega),
            if_neg (show ¬ (m - 1) % 3 = 2 by omega),
            if_pos (show (m - 3) % 3 = 2 by omega),
            if_neg (show ¬ (m - 4) % 3 = 2 by omega)]
          omega
  rw [ha_eq n, hnth]
  show ((if n % 3 = 2 then 2 * n + 1 else 2 * n : ℕ) : ℤ) =
    A047267.P9445888636316524669.a n
  exact (hB n).symm
