import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(6, n)-6]` -/
theorem A047393.P3713174287994045953.correct : A047393.P3713174287994045953.Spec := by
  have hf1 : ∀ j, P3713174287994045953.f1 j = (Nat.xor 6 j : ℤ) - 6 := by
    intro j
    simp only [P3713174287994045953.f1, SequenceMachineLib.memo_apply]
  have hmod : ∀ x : ℕ, Nat.xor 6 x % 8 = Nat.xor 6 (x % 8) := by
    intro x
    have h : (6 ^^^ x) % 2 ^ 3 = (6 % 2 ^ 3) ^^^ (x % 2 ^ 3) := Nat.xor_mod_two_pow
    show (6 ^^^ x) % 8 = 6 ^^^ (x % 8)
    simpa using h
  have hdiv : ∀ x : ℕ, Nat.xor 6 x / 8 = x / 8 := by
    intro x
    have h : (6 ^^^ x) / 2 ^ 3 = (6 / 2 ^ 3) ^^^ (x / 2 ^ 3) := Nat.xor_div_two_pow
    show (6 ^^^ x) / 8 = x / 8
    simpa using h
  have hx : ∀ x : ℕ, Nat.xor 6 x = 8 * (x / 8) + Nat.xor 6 (x % 8) := by
    intro x
    have h1 := hmod x
    have h2 := hdiv x
    have h3 := Nat.div_add_mod (Nat.xor 6 x) 8
    omega
  have hx0 : Nat.xor 6 0 = 6 := by decide
  have hx1 : Nat.xor 6 1 = 7 := by decide
  have hbound : ∀ r : ℕ, r < 8 → Nat.xor 6 r < 8 := by
    intro r hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt7 : ∀ r : ℕ, r < 8 → r ≠ 0 → r ≠ 1 → Nat.xor 6 r < 7 := by
    intro r hr h0 h1
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hrec_iff : ∀ j, (∀ l < j, P3713174287994045953.f1 l < P3713174287994045953.f1 j) ↔ (j % 8 = 0 ∨ j % 8 = 1) := by
    intro j
    constructor
    · intro hrec
      by_contra hjnot
      have hj0 : j % 8 ≠ 0 := fun h => hjnot (Or.inl h)
      have hj1 : j % 8 ≠ 1 := fun h => hjnot (Or.inr h)
      have hlt := hrec (8 * (j / 8) + 1) (by omega)
      rw [hf1 (8 * (j / 8) + 1), hf1 j] at hlt
      have hlt_nat : Nat.xor 6 (8 * (j / 8) + 1) < Nat.xor 6 j := by omega
      have hx_l : Nat.xor 6 (8 * (j / 8) + 1) = 8 * (j / 8) + 7 := by
        rw [hx]
        have hd : (8 * (j / 8) + 1) / 8 = j / 8 := by omega
        have hm : (8 * (j / 8) + 1) % 8 = 1 := by omega
        rw [hd, hm, hx1]
      rw [hx_l, hx j] at hlt_nat
      have hlt7j := hlt7 (j % 8) (Nat.mod_lt j (by norm_num)) hj0 hj1
      omega
    · intro hj l hl
      rw [hf1 l, hf1 j]
      have hnat : Nat.xor 6 l < Nat.xor 6 j := by
        rw [hx l, hx j]
        have hb_l := hbound (l % 8) (Nat.mod_lt l (by norm_num))
        have hjxor : Nat.xor 6 (j % 8) = 6 ∨ Nat.xor 6 (j % 8) = 7 := by
          rcases hj with h | h
          · left
            rw [h]
            exact hx0
          · right
            rw [h]
            exact hx1
        by_cases hdeq : l / 8 = j / 8
        · have hmodlt : l % 8 < j % 8 := by omega
          have hj1eq : j % 8 = 1 := by omega
          have hl0eq : l % 8 = 0 := by omega
          rw [hl0eq, hj1eq, hx0, hx1, hdeq]
          omega
        · have hdivlt : l / 8 < j / 8 := by omega
          rcases hjxor with h | h <;> rw [h] <;> omega
      omega
  have hcount_formula : ∀ m, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 1) m = 2 * (m / 8) + (if m % 8 < 2 then m % 8 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs <;> omega
  have hnth : ∀ n, Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 1) n = 8 * (n / 2) + n % 2 := by
    intro n
    obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r := ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    subst hn
    have hd2 : (2 * q + r) / 2 = q := by omega
    have hm2 : (2 * q + r) % 2 = r := by omega
    have hm_div : (8 * q + r) / 8 = q := by omega
    have hm_mod : (8 * q + r) % 8 = r := by omega
    have hb_m : (8 * q + r) % 8 = 0 ∨ (8 * q + r) % 8 = 1 := by
      rw [hm_mod]
      omega
    have hcount_m : Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 1) (8 * q + r) = 2 * q + r := by
      rw [hcount_formula, hm_div, hm_mod]
      split_ifs <;> omega
    have h1 : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 1) (Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 1) (8 * q + r)) = 8 * q + r := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount_m] at h1
    rw [hd2, hm2]
    exact h1
  have hs : ∀ k, A047393.P14045623607863787034.a k = 8 * (k / 2) + k % 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · have hrec := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ) (fun n a => a (n - 2) + 8) (n := 0) (by norm_num)
          simp only [A047393.P14045623607863787034.a]
          simpa using hrec
        · have hrec := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ) (fun n a => a (n - 2) + 8) (n := 1) (by norm_num)
          simp only [A047393.P14045623607863787034.a]
          simpa using hrec
      · have hk2 : 2 ≤ k := by omega
        have hrec := SequenceMachineLib.rec_of_le ([0, 1] : List ℕ) (fun n a => a (n - 2) + 8) (n := k) (by simpa using hk2)
        have ih' := ih (k - 2) (by omega)
        simp only [A047393.P14045623607863787034.a] at ih'
        simp only [A047393.P14045623607863787034.a]
        rw [hrec]
        have hlt : k - 2 < k := by omega
        simp only [hlt, if_true, ih']
        omega
  intro n
  have hfun : (fun j => ∀ l < j, P3713174287994045953.f1 l < P3713174287994045953.f1 j) = (fun j => j % 8 = 0 ∨ j % 8 = 1) := by
    funext j
    exact propext (hrec_iff j)
  simp only [P3713174287994045953.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth]
  rw [hf1]
  have hxorarg : Nat.xor 6 (8 * (n / 2) + n % 2) = 8 * (n / 2) + Nat.xor 6 (n % 2) := by
    rw [hx]
    have hd : (8 * (n / 2) + n % 2) / 8 = n / 2 := by omega
    have hm : (8 * (n / 2) + n % 2) % 8 = n % 2 := by omega
    rw [hd, hm]
  have hmain : (Nat.xor 6 (8 * (n / 2) + n % 2) : ℤ) - 6 = (A047393.P14045623607863787034.a n : ℤ) := by
    rw [hs n, hxorarg]
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hcases with h | h
    · rw [h, hx0]
      push_cast
      omega
    · rw [h, hx1]
      push_cast
      omega
  simp only [A047393, Nat.add_sub_cancel]
  exact hmain
