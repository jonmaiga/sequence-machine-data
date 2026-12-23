import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(2, n)]+n` -/
theorem A047235.P10637692076229495167.correct : A047235.P10637692076229495167.Spec := by
  have hf1 : ∀ j, P10637692076229495167.f1 j = Nat.xor 2 j := by
    intro j
    simp only [P10637692076229495167.f1, SequenceMachineLib.memo_apply]
  have hmod : ∀ x : ℕ, Nat.xor 2 x % 4 = Nat.xor 2 (x % 4) := by
    intro x
    have h : (2 ^^^ x) % 2 ^ 2 = (2 % 2 ^ 2) ^^^ (x % 2 ^ 2) := Nat.xor_mod_two_pow
    show (2 ^^^ x) % 4 = 2 ^^^ (x % 4)
    simpa using h
  have hdiv : ∀ x : ℕ, Nat.xor 2 x / 4 = x / 4 := by
    intro x
    have h : (2 ^^^ x) / 2 ^ 2 = (2 / 2 ^ 2) ^^^ (x / 2 ^ 2) := Nat.xor_div_two_pow
    show (2 ^^^ x) / 4 = x / 4
    simpa using h
  have hxor : ∀ q r : ℕ, r < 4 → Nat.xor 2 (4 * q + r) = 4 * q + Nat.xor 2 r := by
    intro q r hr
    have hm := hmod (4 * q + r)
    have hd := hdiv (4 * q + r)
    have hm2 : (4 * q + r) % 4 = r := by omega
    have hd2 : (4 * q + r) / 4 = q := by omega
    rw [hm2] at hm
    rw [hd2] at hd
    omega
  have hv_lt : ∀ r : ℕ, r < 2 → Nat.xor 2 r = r + 2 := by
    intro r hr
    interval_cases r <;> decide
  have hv_ge : ∀ r : ℕ, 2 ≤ r → r < 4 → Nat.xor 2 r = r - 2 := by
    intro r hr1 hr2
    interval_cases r <;> decide
  have hf_pm : ∀ j, P10637692076229495167.f1 j = if j % 4 < 2 then j + 2 else j - 2 := by
    intro j
    rw [hf1 j]
    have h_eq : Nat.xor 2 j = 4 * (j / 4) + Nat.xor 2 (j % 4) := by
      have h := hxor (j / 4) (j % 4) (Nat.mod_lt j (by norm_num))
      have hj : 4 * (j / 4) + j % 4 = j := by omega
      rw [hj] at h
      exact h
    rw [h_eq]
    split_ifs with hj
    · rw [hv_lt (j % 4) hj]
      omega
    · have hj2 : 2 ≤ j % 4 := by omega
      have hj3 : j % 4 < 4 := Nat.mod_lt j (by norm_num)
      rw [hv_ge (j % 4) hj2 hj3]
      omega
  have hf1_four0 : ∀ n, P10637692076229495167.f1 (4 * n) = 4 * n + 2 := by
    intro n
    have hcond : (4 * n) % 4 < 2 := by omega
    rw [hf_pm (4 * n), if_pos hcond]
  have hf1_four1 : ∀ n, P10637692076229495167.f1 (4 * n + 1) = 4 * n + 3 := by
    intro n
    have hcond : (4 * n + 1) % 4 < 2 := by omega
    rw [hf_pm (4 * n + 1), if_pos hcond]
  have hrec_iff : ∀ j, (∀ l < j, P10637692076229495167.f1 l < P10637692076229495167.f1 j) ↔ j % 4 < 2 := by
    intro j
    constructor
    · intro hrec
      by_contra hjnot
      have hlt := hrec (4 * (j / 4)) (by omega)
      have hcond : ¬ j % 4 < 2 := hjnot
      rw [hf1_four0 (j / 4), hf_pm j, if_neg hcond] at hlt
      omega
    · intro hj l hl
      rw [hf_pm l, hf_pm j]
      split_ifs <;> omega
  have hcount4 : ∀ k, Nat.count (fun j => j % 4 < 2) (4 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 from by ring]
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      split_ifs <;> omega
  have hnth_even : ∀ k, Nat.nth (fun j => j % 4 < 2) (2 * k) = 4 * k := by
    intro k
    have hpb : (4 * k) % 4 < 2 := by omega
    have hcb : Nat.count (fun j => j % 4 < 2) (4 * k) = 2 * k := hcount4 k
    have h1 : Nat.nth (fun j => j % 4 < 2) (Nat.count (fun j => j % 4 < 2) (4 * k)) = 4 * k := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hcount_odd : ∀ k, Nat.count (fun j => j % 4 < 2) (4 * k + 1) = 2 * k + 1 := by
    intro k
    rw [Nat.count_succ, hcount4 k]
    have hpb : (4 * k) % 4 < 2 := by omega
    rw [if_pos hpb]
  have hnth_odd : ∀ k, Nat.nth (fun j => j % 4 < 2) (2 * k + 1) = 4 * k + 1 := by
    intro k
    have hpb : (4 * k + 1) % 4 < 2 := by omega
    have hcb : Nat.count (fun j => j % 4 < 2) (4 * k + 1) = 2 * k + 1 := hcount_odd k
    have h1 : Nat.nth (fun j => j % 4 < 2) (Nat.count (fun j => j % 4 < 2) (4 * k + 1)) = 4 * k + 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hb0 : A047235.P5560758299185322021.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ) (fun n a => (6 * n : ℤ) - a (n - 1)) (show 0 < ([2] : List ℤ).length by simp)
    simp only [A047235.P5560758299185322021.a]
    simpa using h
  have hb_succ : ∀ m, A047235.P5560758299185322021.a (m + 1) = 6 * ((m + 1 : ℕ) : ℤ) - A047235.P5560758299185322021.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ) (fun n a => (6 * n : ℤ) - a (n - 1)) (show ([2] : List ℤ).length ≤ m + 1 by simp)
    simp only [A047235.P5560758299185322021.a]
    rw [h]
    simp
  have hb : ∀ n, A047235.P5560758299185322021.a n = 3 * (n : ℤ) + 2 - ((n % 2 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [hb0]
      simp
    | succ m ih =>
      rw [hb_succ m, ih]
      have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hm with hm | hm
      · have h1 : (m + 1) % 2 = 1 := by omega
        rw [hm, h1]
        push_cast
        ring
      · have h1 : (m + 1) % 2 = 0 := by omega
        rw [hm, h1]
        push_cast
        ring
  have hfun : (fun j => ∀ l < j, P10637692076229495167.f1 l < P10637692076229495167.f1 j) = (fun j => j % 4 < 2) := by
    funext j
    exact propext (hrec_iff j)
  intro n
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with hpar | hpar
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [hk]
    simp only [P10637692076229495167.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_even k]
    rw [hf1_four0 k]
    have hR : A047235 (2 * k + 1) = A047235.P5560758299185322021.a (2 * k) := by
      simp [A047235]
    rw [hR, hb (2 * k)]
    have hmod2 : (2 * k) % 2 = 0 := by omega
    rw [hmod2]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [hk]
    simp only [P10637692076229495167.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_odd k]
    rw [hf1_four1 k]
    have hR : A047235 (2 * k + 1 + 1) = A047235.P5560758299185322021.a (2 * k + 1) := by
      simp [A047235]
    rw [hR, hb (2 * k + 1)]
    have hmod2 : (2 * k + 1) % 2 = 1 := by omega
    rw [hmod2]
    push_cast
    ring
