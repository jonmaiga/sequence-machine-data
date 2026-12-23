import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(record[xor(1, n+1)]/5)+n` -/
theorem A047301.P7991703265687203176.correct : A047301.P7991703265687203176.Spec := by
  intro n
  have hf' : ∀ k r : ℕ, r < 2 → Nat.xor 1 (2 * k + r) = 2 * k + (1 - r) := by
    intro k r hr
    have hdiv : (1 ^^^ (2 * k + r)) / 2 = k := by
      have hdiv2 : (1 ^^^ (2 * k + r)) / 2 ^ 1 = k := by
        first
          | rw [Nat.xor_div_two_pow]
          | rw [Nat.div_two_pow_xor]
          | rw [Nat.xor_div_pow_two]
        have e : (2 * k + r) / 2 ^ 1 = k := by omega
        rw [e]
        simp
      simpa using hdiv2
    have hmod : (1 ^^^ (2 * k + r)) % 2 = 1 ^^^ r := by
      have hmod2 : (1 ^^^ (2 * k + r)) % 2 ^ 1 = 1 ^^^ r := by
        first
          | rw [Nat.xor_mod_two_pow]
          | rw [Nat.mod_two_pow_xor]
          | rw [Nat.xor_mod_pow_two]
        have e : (2 * k + r) % 2 ^ 1 = r := by omega
        have e1 : (1 : ℕ) % 2 ^ 1 = 1 := by decide
        rw [e, e1]
      simpa using hmod2
    have hval : (1 : ℕ) ^^^ r = 1 - r := by
      interval_cases r <;> decide
    rw [hval] at hmod
    have hdecomp := Nat.div_add_mod (1 ^^^ (2 * k + r)) 2
    rw [hdiv, hmod] at hdecomp
    exact hdecomp.symm
  have hf_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    have h := hf' k 0 (by omega)
    simpa using h
  have hf_odd_nat : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    have h := hf' k 1 (by omega)
    simpa using h
  have hf1_even : ∀ k : ℕ, P7991703265687203176.f1 (2 * k) = 2 * k := by
    intro k
    simp only [P7991703265687203176.f1, SequenceMachineLib.memo_apply]
    exact hf_odd_nat k
  have hf1_odd : ∀ k : ℕ, P7991703265687203176.f1 (2 * k + 1) = 2 * k + 3 := by
    intro k
    simp only [P7991703265687203176.f1, SequenceMachineLib.memo_apply]
    have harg : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [harg, hf_even (k + 1)]
    omega
  have hf1_formula : ∀ m : ℕ, P7991703265687203176.f1 m = if m % 2 = 0 then m else m + 2 := by
    intro m
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      have hmeq : m = 2 * (m / 2) := by omega
      rw [hmeq, hf1_even]
    · rw [if_neg hm]
      have hmeq : m = 2 * (m / 2) + 1 := by omega
      rw [hmeq, hf1_odd]
  have hp : ∀ j : ℕ, (∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) ↔ j = 0 ∨ j % 2 = 1 := by
    intro j
    constructor
    · intro hj
      by_contra hne
      push_neg at hne
      have hjmod : j % 2 = 0 := by omega
      have hlt := hj (j - 1) (by omega)
      rw [hf1_formula (j - 1), hf1_formula j, if_pos hjmod,
        if_neg (show ¬ (j - 1) % 2 = 0 by omega)] at hlt
      omega
    · intro hj l hl
      rw [hf1_formula l, hf1_formula j]
      rcases hj with hj0 | hjmod
      · subst hj0
        exfalso
        omega
      · rw [if_neg (show ¬ j % 2 = 0 by omega)]
        by_cases hlmod : l % 2 = 0
        · rw [if_pos hlmod]
          omega
        · rw [if_neg hlmod]
          omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) (2 * m + 1) = m + 1 := by
    intro m
    induction m with
    | zero =>
      have p0 : ∀ l < 0, P7991703265687203176.f1 l < P7991703265687203176.f1 0 := by
        intro l hl
        omega
      rw [show (2 * 0 + 1 : ℕ) = 0 + 1 by ring, Nat.count_succ, if_pos p0]
      simp
    | succ m ih =>
      have p1 : ∀ l < 2 * m + 1, P7991703265687203176.f1 l < P7991703265687203176.f1 (2 * m + 1) :=
        (hp (2 * m + 1)).mpr (Or.inr (by omega))
      have p2 : ¬ ∀ l < 2 * m + 2, P7991703265687203176.f1 l < P7991703265687203176.f1 (2 * m + 2) := by
        intro h
        have h2 := (hp (2 * m + 2)).mp h
        rcases h2 with h2 | h2 <;> omega
      have step : Nat.count (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) (2 * (m + 1) + 1) = Nat.count (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) (2 * m + 1) + 1 := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Nat.count_succ, if_neg p2,
          show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.count_succ, if_pos p1]
      rw [step, ih]
  have hnth_succ : ∀ m : ℕ, Nat.nth (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) (m + 1) = 2 * m + 1 := by
    intro m
    have hp_at : ∀ l < 2 * m + 1, P7991703265687203176.f1 l < P7991703265687203176.f1 (2 * m + 1) :=
      (hp (2 * m + 1)).mpr (Or.inr (by omega))
    have h1 : Nat.nth (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j)
        (Nat.count (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) (2 * m + 1)) = 2 * m + 1 := by
      apply Nat.nth_count <;> assumption
    rw [hcount m] at h1
    exact h1
  have hnth_zero : Nat.nth (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) 0 = 0 := by
    have hp0 : ∀ l < 0, P7991703265687203176.f1 l < P7991703265687203176.f1 0 := by
      intro l hl
      omega
    have h1 : Nat.nth (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j)
        (Nat.count (fun j => ∀ l < j, P7991703265687203176.f1 l < P7991703265687203176.f1 j) 0) = 0 := by
      apply Nat.nth_count <;> assumption
    simpa using h1
  have hf0 : P7991703265687203176.f1 0 = 0 := by
    have h := hf1_even 0
    simpa using h
  cases n with
  | zero =>
    simp only [P7991703265687203176.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_zero, hf0]
    simp only [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by norm_num), if_pos (by norm_num)]
    norm_num
  | succ m =>
    simp only [P7991703265687203176.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_succ m, hf1_odd m,
      A047301, A047301.P17165125313469114457.a, Nat.add_sub_cancel]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), if_pos (by positivity)]
    have harg : ((1 + 7 * (((m + 1 : ℕ) : ℚ))) / 5 + 1 / 2) =
        (((2 * m + 3 : ℕ) : ℚ) / 5 + 1 / 2) + (((m + 1 : ℕ) : ℤ) : ℚ) := by
      push_cast
      ring
    rw [harg]
    first
      | rw [Int.floor_add_int]
      | rw [Int.floor_add_intCast]
      | simp
