import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n*(-1)^floor(n/3)]` -/
theorem A047240.P623686274669445329.correct : A047240.P623686274669445329.Spec := by
  have hfloor : ∀ j : ℕ, ⌊(j : ℚ) / 3⌋ = ((j / 3 : ℕ) : ℤ) := by
    intro j
    rw [Int.floor_eq_iff]
    have hcast : (((j / 3 : ℕ) : ℤ) : ℚ) = ((j / 3 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [hcast]
    have hdecomp : (j : ℚ) = 3 * ((j / 3 : ℕ) : ℚ) + ((j % 3 : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod j 3).symm
    have hr_lt : ((j % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt j (show 0 < 3 by norm_num)
    have hr_nonneg : (0 : ℚ) ≤ ((j % 3 : ℕ) : ℚ) := by
      exact_mod_cast Nat.zero_le _
    constructor <;> linarith
  have hf1_eq : ∀ j, P623686274669445329.f1 j = (j : ℚ) * (-1 : ℚ) ^ (j / 3) := by
    intro j
    simp only [P623686274669445329.f1, SequenceMachineLib.memo_apply, hfloor j, zpow_natCast]
  have hpow : ∀ k : ℕ, (-1 : ℚ) ^ k = if Even k then 1 else -1 := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · rw [if_pos hk]
      obtain ⟨m, hm⟩ := hk
      rw [hm]
      have e : m + m = 2 * m := by ring
      rw [e, pow_mul]
      simp
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      rw [if_neg hne]
      obtain ⟨m, hm⟩ := hk
      rw [hm, pow_succ, pow_mul]
      simp
  have hf_even : ∀ j, Even (j / 3) → P623686274669445329.f1 j = (j : ℚ) := by
    intro j hj
    rw [hf1_eq j, hpow (j / 3), if_pos hj]
    simp
  have hf_odd : ∀ j, Odd (j / 3) → P623686274669445329.f1 j = -(j : ℚ) := by
    intro j hj
    rw [hf1_eq j, hpow (j / 3), if_neg (Nat.not_even_iff_odd.mpr hj)]
    ring
  have hf_le : ∀ l, P623686274669445329.f1 l ≤ (l : ℚ) := by
    intro l
    rw [hf1_eq l, hpow (l / 3)]
    have hl0 : (0 : ℚ) ≤ (l : ℚ) := by exact_mod_cast Nat.zero_le l
    split_ifs with _
    · simp
    · linarith
  have hrec_iff : ∀ j, (∀ l < j, P623686274669445329.f1 l < P623686274669445329.f1 j) ↔ j % 6 < 3 := by
    intro j
    constructor
    · intro hrec
      by_contra hnot
      have hjmod : (j / 3) % 2 = 1 := by omega
      have hodd : Odd (j / 3) := Nat.odd_iff.mpr hjmod
      have hjpos : 0 < j := by omega
      have h0 := hrec 0 hjpos
      have hf0 : P623686274669445329.f1 0 = 0 := by
        rw [hf1_eq 0]
        simp
      rw [hf_odd j hodd, hf0] at h0
      have hj0q : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hjpos
      linarith
    · intro hj l hl
      have hevenmod : (j / 3) % 2 = 0 := by omega
      have heven : Even (j / 3) := Nat.even_iff.mpr hevenmod
      rw [hf_even j heven]
      have hle := hf_le l
      have hltq : (l : ℚ) < (j : ℚ) := by exact_mod_cast hl
      linarith
  have hcount6 : ∀ m, Nat.count (fun j => j % 6 < 3) (6 * m) = 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : 6 * (m + 1) = (((((6 * m + 1) + 1) + 1) + 1) + 1) + 1 := by ring
      rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      split_ifs <;> omega
  have hcount_aux : ∀ m r, r < 3 → Nat.count (fun j => j % 6 < 3) (6 * m + r) = 3 * m + r := by
    intro m r hr
    interval_cases r
    · simp [hcount6 m]
    · rw [Nat.count_succ, hcount6 m]
      split_ifs <;> omega
    · have e : 6 * m + 2 = (6 * m + 1) + 1 := by ring
      rw [e, Nat.count_succ, Nat.count_succ, hcount6 m]
      split_ifs <;> omega
  have hpb : ∀ n, (n + 3 * (n / 3)) % 6 < 3 := by
    intro n
    have hb : n + 3 * (n / 3) = 6 * (n / 3) + n % 3 := by omega
    have hr : n % 3 < 3 := Nat.mod_lt n (show 0 < 3 by norm_num)
    have hm : (6 * (n / 3) + n % 3) % 6 = n % 3 := by omega
    rw [hb, hm]
    exact hr
  have hcount_b : ∀ n, Nat.count (fun j => j % 6 < 3) (n + 3 * (n / 3)) = n := by
    intro n
    have hb : n + 3 * (n / 3) = 6 * (n / 3) + n % 3 := by omega
    have h := hcount_aux (n / 3) (n % 3) (Nat.mod_lt n (show 0 < 3 by norm_num))
    rw [hb, h]
    omega
  have hnth : ∀ n, Nat.nth (fun j => j % 6 < 3) n = n + 3 * (n / 3) := by
    intro n
    have hpb_n := hpb n
    have hcount_n := hcount_b n
    have h1 : Nat.nth (fun j => j % 6 < 3) (Nat.count (fun j => j % 6 < 3) (n + 3 * (n / 3))) = n + 3 * (n / 3) := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount_n] at h1
    exact h1
  have hfun : (fun j => ∀ l < j, P623686274669445329.f1 l < P623686274669445329.f1 j) = (fun j => j % 6 < 3) := by
    funext j
    exact propext (hrec_iff j)
  intro n
  have hb_div : (n + 3 * (n / 3)) / 3 = 2 * (n / 3) := by omega
  have hev : Even ((n + 3 * (n / 3)) / 3) := by
    rw [hb_div]
    exact ⟨n / 3, by ring⟩
  have hfb : P623686274669445329.f1 (n + 3 * (n / 3)) = ((n + 3 * (n / 3) : ℕ) : ℚ) := hf_even _ hev
  have ha : P623686274669445329.a n = ((n + 3 * (n / 3) : ℕ) : ℚ) := by
    simp only [P623686274669445329.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth n, hfb]
  have hA : (A047240 (n + 1) : ℚ) = ((n + 3 * (n / 3) : ℕ) : ℚ) := by
    simp only [A047240, A047240.P12426326229461583847.a, SequenceMachineLib.memo_apply]
    rw [show n + 1 - 1 = n by omega, hfloor n]
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring
  rw [ha, hA]
