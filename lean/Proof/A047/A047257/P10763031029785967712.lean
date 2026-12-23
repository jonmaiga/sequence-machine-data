import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(5, n)]-(n+1)` -/
theorem A047257.P10763031029785967712.correct : A047257.P10763031029785967712.Spec := by
  have hf1 : ∀ j, P10763031029785967712.f1 j = Nat.xor 5 j := by
    intro j
    simp only [P10763031029785967712.f1, SequenceMachineLib.memo_apply]
  have hmod : ∀ x : ℕ, Nat.xor 5 x % 8 = Nat.xor 5 (x % 8) := by
    intro x
    have h : (5 ^^^ x) % 2 ^ 3 = (5 % 2 ^ 3) ^^^ (x % 2 ^ 3) := Nat.xor_mod_two_pow
    show (5 ^^^ x) % 8 = 5 ^^^ (x % 8)
    simpa using h
  have hdiv : ∀ x : ℕ, Nat.xor 5 x / 8 = x / 8 := by
    intro x
    have h : (5 ^^^ x) / 2 ^ 3 = (5 / 2 ^ 3) ^^^ (x / 2 ^ 3) := Nat.xor_div_two_pow
    show (5 ^^^ x) / 8 = x / 8
    simpa using h
  have hblock : ∀ q r : ℕ, r < 8 → Nat.xor 5 (8 * q + r) = 8 * q + Nat.xor 5 r := by
    intro q r hr
    have hm := hmod (8 * q + r)
    have hd := hdiv (8 * q + r)
    have hm2 : (8 * q + r) % 8 = r := by omega
    have hd2 : (8 * q + r) / 8 = q := by omega
    rw [hm2] at hm
    rw [hd2] at hd
    omega
  have hf_block : ∀ q r : ℕ, r < 8 →
      P10763031029785967712.f1 (8 * q + r) = 8 * q + Nat.xor 5 r := by
    intro q r hr
    rw [hf1 (8 * q + r)]
    exact hblock q r hr
  have htab_le : ∀ r : ℕ, r < 8 → Nat.xor 5 r ≤ 7 := by
    intro r hr
    interval_cases r <;> decide
  have hf_le : ∀ x : ℕ, P10763031029785967712.f1 x ≤ 8 * (x / 8) + 7 := by
    intro x
    have h := hf_block (x / 8) (x % 8) (Nat.mod_lt x (by norm_num))
    rw [show 8 * (x / 8) + x % 8 = x by omega] at h
    rw [h]
    have hb := htab_le (x % 8) (Nat.mod_lt x (by norm_num))
    omega
  have hf_zero : ∀ q : ℕ, P10763031029785967712.f1 (8 * q) = 8 * q + 5 := by
    intro q
    have h := hf_block q 0 (by norm_num)
    have hx : Nat.xor 5 0 = 5 := by decide
    rw [hx] at h
    simpa using h
  have hf_one : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 1) = 8 * q + 4 := by
    intro q
    have h := hf_block q 1 (by norm_num)
    have hx : Nat.xor 5 1 = 4 := by decide
    rwa [hx] at h
  have hf_two : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 2) = 8 * q + 7 := by
    intro q
    have h := hf_block q 2 (by norm_num)
    have hx : Nat.xor 5 2 = 7 := by decide
    rwa [hx] at h
  have hf_three : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 3) = 8 * q + 6 := by
    intro q
    have h := hf_block q 3 (by norm_num)
    have hx : Nat.xor 5 3 = 6 := by decide
    rwa [hx] at h
  have hf_four : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 4) = 8 * q + 1 := by
    intro q
    have h := hf_block q 4 (by norm_num)
    have hx : Nat.xor 5 4 = 1 := by decide
    rwa [hx] at h
  have hf_five : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 5) = 8 * q := by
    intro q
    have h := hf_block q 5 (by norm_num)
    have hx : Nat.xor 5 5 = 0 := by decide
    rw [hx] at h
    simpa using h
  have hf_six : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 6) = 8 * q + 3 := by
    intro q
    have h := hf_block q 6 (by norm_num)
    have hx : Nat.xor 5 6 = 3 := by decide
    rwa [hx] at h
  have hf_seven : ∀ q : ℕ, P10763031029785967712.f1 (8 * q + 7) = 8 * q + 2 := by
    intro q
    have h := hf_block q 7 (by norm_num)
    have hx : Nat.xor 5 7 = 2 := by decide
    rwa [hx] at h
  have hrec_iff : ∀ j : ℕ,
      (∀ l < j, P10763031029785967712.f1 l < P10763031029785967712.f1 j) ↔
        j % 8 = 0 ∨ j % 8 = 2 := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 8 ∧ j = 8 * q + r :=
      ⟨j / 8, j % 8, Nat.mod_lt j (by norm_num), by omega⟩
    subst hj
    interval_cases r
    · constructor
      · intro _
        left
        omega
      · intro _ l hl
        simp only [add_zero]
        rw [hf_zero q]
        have hle := hf_le l
        have hltdiv : l / 8 < q := by omega
        omega
    · constructor
      · intro hrec
        have hlt := hrec (8 * q) (by omega)
        rw [hf_zero q, hf_one q] at hlt
        omega
      · intro hbad
        exfalso
        omega
    · constructor
      · intro _
        right
        omega
      · intro _ l hl
        rw [hf_two q]
        by_cases hl1 : l < 8 * q
        · have hle := hf_le l
          have hltdiv : l / 8 < q := by omega
          omega
        · have hlor : l = 8 * q ∨ l = 8 * q + 1 := by omega
          rcases hlor with rfl | rfl
          · rw [hf_zero q]
            omega
          · rw [hf_one q]
            omega
    · constructor
      · intro hrec
        have hlt := hrec (8 * q + 2) (by omega)
        rw [hf_two q, hf_three q] at hlt
        omega
      · intro hbad
        exfalso
        omega
    · constructor
      · intro hrec
        have hlt := hrec (8 * q + 2) (by omega)
        rw [hf_two q, hf_four q] at hlt
        omega
      · intro hbad
        exfalso
        omega
    · constructor
      · intro hrec
        have hlt := hrec (8 * q + 2) (by omega)
        rw [hf_two q, hf_five q] at hlt
        omega
      · intro hbad
        exfalso
        omega
    · constructor
      · intro hrec
        have hlt := hrec (8 * q + 2) (by omega)
        rw [hf_two q, hf_six q] at hlt
        omega
      · intro hbad
        exfalso
        omega
    · constructor
      · intro hrec
        have hlt := hrec (8 * q + 2) (by omega)
        rw [hf_two q, hf_seven q] at hlt
        omega
      · intro hbad
        exfalso
        omega
  have hcount_formula : ∀ m : ℕ,
      Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) m =
        2 * (m / 8) + (if m % 8 = 0 then 0 else if m % 8 ≤ 2 then 1 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.count_succ, ih]
      split_ifs <;> omega
  have hcount8 : ∀ q : ℕ, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * q) = 2 * q := by
    intro q
    rw [hcount_formula]
    have hd : (8 * q) / 8 = q := by omega
    have hm : (8 * q) % 8 = 0 := by omega
    rw [hd, hm]
    simp
  have hcount8_two : ∀ q : ℕ,
      Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * q + 2) = 2 * q + 1 := by
    intro q
    rw [hcount_formula]
    have hd : (8 * q + 2) / 8 = q := by omega
    have hm : (8 * q + 2) % 8 = 2 := by omega
    rw [hd, hm]
    simp
  have hnth_even : ∀ q : ℕ, Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) (2 * q) = 8 * q := by
    intro q
    have hpb : (8 * q) % 8 = 0 ∨ (8 * q) % 8 = 2 := Or.inl (by omega)
    have hcb := hcount8 q
    have h1 : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2)
        (Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * q)) = 8 * q := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hnth_odd : ∀ q : ℕ,
      Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) (2 * q + 1) = 8 * q + 2 := by
    intro q
    have hpb : (8 * q + 2) % 8 = 0 ∨ (8 * q + 2) % 8 = 2 := Or.inr (by omega)
    have hcb := hcount8_two q
    have h1 : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2)
        (Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * q + 2)) = 8 * q + 2 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hpow_even : ∀ q : ℕ, (-1 : ℤ) ^ (2 * q) = 1 := by
    intro q
    simp [pow_mul]
  have hpow_odd : ∀ q : ℕ, (-1 : ℤ) ^ (2 * q + 1) = -1 := by
    intro q
    rw [pow_add, pow_mul]
    simp
  have hpow_two_add : ∀ q : ℕ, (-1 : ℤ) ^ (2 * q + 2) = 1 := by
    intro q
    have h := hpow_even (q + 1)
    rwa [show 2 * (q + 1) = 2 * q + 2 by ring] at h
  have hpow_succ_succ : ∀ q : ℕ, (-1 : ℤ) ^ (2 * q + 1 + 1) = 1 := by
    intro q
    have h := hpow_even (q + 1)
    rwa [show 2 * (q + 1) = 2 * q + 1 + 1 by ring] at h
  intro n
  obtain ⟨q, hn⟩ : ∃ q : ℕ, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩
  have hfun : (fun j => ∀ l < j, P10763031029785967712.f1 l < P10763031029785967712.f1 j) =
      (fun j => j % 8 = 0 ∨ j % 8 = 2) := by
    funext j
    exact propext (hrec_iff j)
  rcases hn with rfl | rfl
  · simp only [P10763031029785967712.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hfun]
    rw [hnth_even q, hf_zero q]
    simp [A047257, A047257.P17360872395196729872.a, hpow_even, hpow_odd] <;> ring
  · simp only [P10763031029785967712.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hfun]
    rw [hnth_odd q, hf_two q]
    simp [A047257, A047257.P17360872395196729872.a, hpow_even, hpow_odd,
      hpow_two_add, hpow_succ_succ] <;> ring
