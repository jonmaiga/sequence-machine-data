import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(n%2, record[xor(3, n)])` -/
theorem A047398.P8717041914132794405.correct : A047398.P8717041914132794405.Spec := by
  have hf1 : ∀ j, P8717041914132794405.f1 j = Nat.xor 3 j := by
    intro j
    simp only [P8717041914132794405.f1, SequenceMachineLib.memo_apply]
  have hmod3 : ∀ x : ℕ, Nat.xor 3 x % 4 = Nat.xor 3 (x % 4) := by
    intro x
    have h : (3 ^^^ x) % 2 ^ 2 = (3 % 2 ^ 2) ^^^ (x % 2 ^ 2) := Nat.xor_mod_two_pow
    show (3 ^^^ x) % 4 = 3 ^^^ (x % 4)
    simpa using h
  have hdiv3 : ∀ x : ℕ, Nat.xor 3 x / 4 = x / 4 := by
    intro x
    have h : (3 ^^^ x) / 2 ^ 2 = (3 / 2 ^ 2) ^^^ (x / 2 ^ 2) := Nat.xor_div_two_pow
    show (3 ^^^ x) / 4 = x / 4
    simpa using h
  have hxor : ∀ q r : ℕ, r < 4 → Nat.xor 3 (4 * q + r) = 4 * q + (3 - r) := by
    intro q r hr
    have hm := hmod3 (4 * q + r)
    have hd := hdiv3 (4 * q + r)
    have hm2 : (4 * q + r) % 4 = r := by omega
    have hd2 : (4 * q + r) / 4 = q := by omega
    rw [hm2] at hm
    rw [hd2] at hd
    have h3r : Nat.xor 3 r = 3 - r := by
      interval_cases r <;> decide
    rw [h3r] at hm
    omega
  have hxor_j : ∀ j : ℕ, Nat.xor 3 j = 4 * (j / 4) + (3 - j % 4) := by
    intro j
    have h := hxor (j / 4) (j % 4) (Nat.mod_lt j (by norm_num))
    have hj : 4 * (j / 4) + j % 4 = j := by omega
    rw [hj] at h
    exact h
  have hx0 : ∀ q : ℕ, Nat.xor 3 (4 * q) = 4 * q + 3 := by
    intro q
    have h := hxor q 0 (by norm_num)
    simpa using h
  have hrec_iff : ∀ j, (∀ l < j, P8717041914132794405.f1 l < P8717041914132794405.f1 j) ↔ j % 4 = 0 := by
    intro j
    constructor
    · intro hrec
      by_contra hjnot
      have hlt := hrec (4 * (j / 4)) (by omega)
      rw [hf1 (4 * (j / 4)), hf1 j, hxor_j j, hx0 (j / 4)] at hlt
      omega
    · intro hj l hl
      rw [hf1 l, hf1 j, hxor_j l, hxor_j j]
      omega
  have hcount_formula : ∀ m, Nat.count (fun j => j % 4 = 0) m = (m + 3) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hnth : ∀ n, Nat.nth (fun j => j % 4 = 0) n = 4 * n := by
    intro n
    have hpb : (4 * n) % 4 = 0 := by omega
    have hcb : Nat.count (fun j => j % 4 = 0) (4 * n) = n := by
      rw [hcount_formula]
      omega
    have h1 : Nat.nth (fun j => j % 4 = 0) (Nat.count (fun j => j % 4 = 0) (4 * n)) = 4 * n := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hmod1 : ∀ x : ℕ, Nat.xor 1 x % 2 = Nat.xor 1 (x % 2) := by
    intro x
    have h : (1 ^^^ x) % 2 ^ 1 = (1 % 2 ^ 1) ^^^ (x % 2 ^ 1) := Nat.xor_mod_two_pow
    show (1 ^^^ x) % 2 = 1 ^^^ (x % 2)
    simpa using h
  have hdiv1 : ∀ x : ℕ, Nat.xor 1 x / 2 = x / 2 := by
    intro x
    have h : (1 ^^^ x) / 2 ^ 1 = (1 / 2 ^ 1) ^^^ (x / 2 ^ 1) := Nat.xor_div_two_pow
    show (1 ^^^ x) / 2 = x / 2
    simpa using h
  have hz : ∀ x : ℕ, Nat.xor 0 x = x := by
    intro x
    simp
  have hxfinal : ∀ n : ℕ, Nat.xor (n % 2) (4 * n + 3) = 4 * n + 2 + (n + 1) % 2 := by
    intro n
    have hlt2 : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with h | h
    · have h2 : (n + 1) % 2 = 1 := by omega
      rw [h, hz, h2]
    · have hm := hmod1 (4 * n + 3)
      have hd := hdiv1 (4 * n + 3)
      have hm2 : (4 * n + 3) % 2 = 1 := by omega
      have hd2 : (4 * n + 3) / 2 = 2 * n + 1 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      rw [hm2] at hm
      rw [hd2] at hd
      have h11 : Nat.xor 1 1 = 0 := by decide
      rw [h11] at hm
      rw [h, h2]
      omega
  have htarget : ∀ n : ℕ, A047398 (n + 1) = ((4 * (n + 1) + (n + 1) % 2 : ℕ) : ℤ) - 2 := by
    intro n
    simp [A047398, A047398.P3880250006736175098.a]
  intro n
  have hfun : (fun j => ∀ l < j, P8717041914132794405.f1 l < P8717041914132794405.f1 j) = (fun j => j % 4 = 0) := by
    funext j
    exact propext (hrec_iff j)
  simp only [P8717041914132794405.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth]
  rw [hf1 (4 * n), hx0 n, hxfinal n, htarget n]
  push_cast
  ring
