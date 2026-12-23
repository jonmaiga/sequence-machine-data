import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(4, n)/4]` -/
theorem A047393.P4480588127557580041.correct : A047393.P4480588127557580041.Spec := by
  show ∀ n, (P4480588127557580041.a n : ℤ) = A047393 (n + 1)
  have h0 : P14045623607863787034.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 8) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [0, 1].length by decide)]
    decide
  have h1 : P14045623607863787034.a 1 = 1 := by
    show SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 8) 1 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < [0, 1].length by decide)]
    decide
  have hrec : ∀ n : ℕ, 2 ≤ n → P14045623607863787034.a n = P14045623607863787034.a (n - 2) + 8 := by
    intro n hn
    show SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 8) n =
      SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 8) (n - 2) + 8
    rw [SequenceMachineLib.rec_of_le _ _ (show [0, 1].length ≤ n by simpa using hn)]
    simp [show n - 2 < n by omega]
  have hpair : ∀ k : ℕ, P14045623607863787034.a (2 * k) = 8 * k ∧
      P14045623607863787034.a (2 * k + 1) = 8 * k + 1 := by
    intro k
    induction k with
    | zero =>
      constructor <;> simp [h0, h1]
    | succ k ih =>
      constructor
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e]
        have h := hrec (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 2 = 2 * k by omega] at h
        rw [h, ih.1]
        ring
      · have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
        rw [e]
        have h := hrec (2 * k + 1 + 2) (by omega)
        rw [show 2 * k + 1 + 2 - 2 = 2 * k + 1 by omega] at h
        rw [h, ih.2]
        ring
  have hblock : ∀ q r : ℕ, r < 8 → (8 * q + r) ^^^ 4 = 8 * q + (r ^^^ 4) := by
    intro q r hr
    have hlow : ∀ s i : ℕ, s < 8 → i < 3 → (8 * q + s).testBit i = s.testBit i := by
      intro s i hs hi
      have hmod : (8 * q + s) % 2 ^ 3 = s := by omega
      have h := congrArg (fun x : ℕ => x.testBit i) hmod
      rw [Nat.testBit_mod_two_pow] at h
      simpa [hi] using h
    have hhigh : ∀ s i : ℕ, s < 8 → (8 * q + s).testBit (i + 3) = q.testBit i := by
      intro s i hs
      have hdiv : (8 * q + s) / 2 ^ 3 = q := by omega
      have h := congrArg (fun x : ℕ => x.testBit i) hdiv
      rw [Nat.testBit_div_two_pow] at h
      exact h
    have hS3 : r ^^^ 4 < 2 ^ 3 := by
      apply Nat.xor_lt_two_pow <;> omega
    have hS : r ^^^ 4 < 8 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    by_cases hi : i < 3
    · rw [hlow r i hr hi, hlow (r ^^^ 4) i hS hi, Nat.testBit_xor]
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t + 3 := ⟨i - 3, by omega⟩
      have h4 : (4 : ℕ).testBit (t + 3) = false := by
        have e : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [e]
        exact Nat.testBit_two_pow_of_ne (by omega)
      rw [hhigh r t hr, hhigh (r ^^^ 4) t hS, h4]
      simp
  have hxorj : ∀ j : ℕ, 4 ^^^ j = 8 * (j / 8) + ((j % 8) ^^^ 4) := by
    intro j
    have h := hblock (j / 8) (j % 8) (Nat.mod_lt j (by norm_num))
    rw [Nat.div_add_mod] at h
    rw [Nat.xor_comm]
    exact h
  have hx0 : (0 : ℕ) ^^^ 4 = 4 := by decide
  have hx1 : (1 : ℕ) ^^^ 4 = 5 := by decide
  have hx2 : (2 : ℕ) ^^^ 4 = 6 := by decide
  have hx3 : (3 : ℕ) ^^^ 4 = 7 := by decide
  have hx4 : (4 : ℕ) ^^^ 4 = 0 := by decide
  have hx5 : (5 : ℕ) ^^^ 4 = 1 := by decide
  have hx6 : (6 : ℕ) ^^^ 4 = 2 := by decide
  have hx7 : (7 : ℕ) ^^^ 4 = 3 := by decide
  have hcond : ∀ n j : ℕ, (n : ℚ) < P4480588127557580041.f1 j ↔ 4 * n < 4 ^^^ j := by
    intro n j
    have hf : P4480588127557580041.f1 j = ((4 ^^^ j : ℕ) : ℚ) / 4 := by
      simp [P4480588127557580041.f1]
    rw [hf]
    constructor
    · intro h
      have h' : ((4 * n : ℕ) : ℚ) < ((4 ^^^ j : ℕ) : ℚ) := by
        push_cast
        linarith [h]
      exact_mod_cast h'
    · intro h
      have h' : ((4 * n : ℕ) : ℚ) < ((4 ^^^ j : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      linarith
  have key : ∀ n m : ℕ, (n : ℚ) < P4480588127557580041.f1 m →
      (∀ j : ℕ, j < m → ¬ (n : ℚ) < P4480588127557580041.f1 j) →
      Nat.nth (fun j : ℕ => (n : ℚ) < P4480588127557580041.f1 j) 0 = m := by
    intro n m hm hbefore
    have hcount : Nat.count (fun j : ℕ => (n : ℚ) < P4480588127557580041.f1 j) m = 0 := by
      rw [Nat.count_eq_card_filter_range]
      have hf : Finset.filter (fun j : ℕ => (n : ℚ) < P4480588127557580041.f1 j) (Finset.range m) = ∅ := by
        ext j
        constructor
        · intro hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact absurd hj.2 (hbefore j hj.1)
        · intro hj
          simp at hj
      rw [hf]
      simp
    have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < P4480588127557580041.f1 j) hm
    rw [hcount] at h
    exact h
  intro n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by ring]
    have hm : ((2 * k : ℕ) : ℚ) < P4480588127557580041.f1 (8 * k) := by
      rw [hcond]
      have hd : (8 * k) / 8 = k := by omega
      have hmo : (8 * k) % 8 = 0 := by omega
      rw [hxorj (8 * k), hd, hmo, hx0]
      omega
    have hbefore : ∀ j : ℕ, j < 8 * k → ¬ ((2 * k : ℕ) : ℚ) < P4480588127557580041.f1 j := by
      intro j hj
      rw [hcond]
      intro hlt
      rw [hxorj] at hlt
      have hj_eq : j = 8 * (j / 8) + j % 8 := (Nat.div_add_mod j 8).symm
      have hcases : j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 3 ∨ j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 ∨ j % 8 = 7 := by omega
      rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hlt hj_eq <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] at hlt <;> omega
    have hnth := key (2 * k) (8 * k) hm hbefore
    have ha : P4480588127557580041.a (2 * k) = 8 * k := by
      show SequenceMachineLib.nth (fun j : ℕ => ((2 * k : ℕ) : ℚ) < P4480588127557580041.f1 j) 0 = 8 * k
      rw [SequenceMachineLib.nth_eq]
      exact hnth
    show ((P4480588127557580041.a (2 * k) : ℕ) : ℤ) = A047393 (2 * k + 1)
    unfold A047393
    simp only [Nat.add_sub_cancel]
    rw [ha, (hpair k).1]
  · subst hk
    have hm : ((2 * k + 1 : ℕ) : ℚ) < P4480588127557580041.f1 (8 * k + 1) := by
      rw [hcond]
      have hd : (8 * k + 1) / 8 = k := by omega
      have hmo : (8 * k + 1) % 8 = 1 := by omega
      rw [hxorj (8 * k + 1), hd, hmo, hx1]
      omega
    have hbefore : ∀ j : ℕ, j < 8 * k + 1 → ¬ ((2 * k + 1 : ℕ) : ℚ) < P4480588127557580041.f1 j := by
      intro j hj
      rw [hcond]
      intro hlt
      rw [hxorj] at hlt
      have hj_eq : j = 8 * (j / 8) + j % 8 := (Nat.div_add_mod j 8).symm
      have hcases : j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 3 ∨ j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 ∨ j % 8 = 7 := by omega
      rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hlt hj_eq <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] at hlt <;> omega
    have hnth := key (2 * k + 1) (8 * k + 1) hm hbefore
    have ha : P4480588127557580041.a (2 * k + 1) = 8 * k + 1 := by
      show SequenceMachineLib.nth (fun j : ℕ => ((2 * k + 1 : ℕ) : ℚ) < P4480588127557580041.f1 j) 0 = 8 * k + 1
      rw [SequenceMachineLib.nth_eq]
      exact hnth
    show ((P4480588127557580041.a (2 * k + 1) : ℕ) : ℤ) = A047393 (2 * k + 1 + 1)
    unfold A047393
    simp only [Nat.add_sub_cancel]
    rw [ha, (hpair k).2]
