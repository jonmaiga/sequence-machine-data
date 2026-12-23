import SequenceMachineLib.Basic
import Mathlib.Tactic
import Prog.A213.A2137

namespace A213724.P8261088376780802640.Proof

open scoped BigOperators

private lemma floor_div_two (n : ℕ) : ⌊(n : ℚ) / 2⌋.toNat = n / 2 := by
  have hfl : ⌊(n : ℚ) / 2⌋ = (n / 2 : ℕ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have h : (2 : ℕ) * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hq : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
      rw [Int.cast_natCast]; linarith
    · have h : n < 2 * (n / 2 + 1) := by omega
      have hq : (n : ℚ) < (2 : ℚ) * (((n / 2 : ℕ) : ℚ) + 1) := by exact_mod_cast h
      rw [Int.cast_natCast]; linarith
  rw [hfl]
  omega

private lemma pow2_cast_real (k : ℕ) : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
  rw [Real.rpow_natCast]
  norm_cast

private lemma a036987_eq (n : ℕ) :
    A036987 n = if 2 ^ Nat.log 2 (n + 1) = n + 1 then 1 else 0 := by
  rw [A036987, A036987.P1789601236562705309.a, SequenceMachineLib.memo_apply]
  set k := Nat.log 2 (n + 1) with hk_def
  have hle : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hceil2 : ⌈Real.logb 2 (n + 2 : ℝ)⌉ = (k : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [show (((k : ℤ) + 1 : ℤ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hpos2, pow2_cast_real]
      exact_mod_cast (show 2 ^ k < n + 2 by omega)
    · rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos2, pow2_cast_real]
      exact_mod_cast (show n + 2 ≤ 2 ^ (k + 1) by omega)
  change ⌈Real.logb 2 ((n : ℝ) + 2)⌉ - ⌈Real.logb 2 ((n : ℝ) + 1)⌉ = _
  rw [show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
      show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at *
  by_cases hpow : 2 ^ k = n + 1
  · simp only [hpow, ↓reduceIte]
    have hceil1 : ⌈Real.logb 2 ((n + 1 : ℕ) : ℝ)⌉ = (k : ℤ) := by
      rw [← hpow]
      have : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Int.ceil_natCast]
    rw [hceil2, hceil1]; ring
  · simp only [hpow, ↓reduceIte]
    have hceil1 : ⌈Real.logb 2 ((n + 1 : ℕ) : ℝ)⌉ = (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      constructor
      · rw [show (((k : ℤ) + 1 : ℤ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) hpos1, pow2_cast_real]
        exact_mod_cast (show 2 ^ k < n + 1 by omega)
      · rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        rw [Real.logb_le_iff_le_rpow (by norm_num) hpos1, pow2_cast_real]
        exact_mod_cast (show n + 1 ≤ 2 ^ (k + 1) by omega)
    rw [hceil2, hceil1]; ring

private lemma a043545_eq (n : ℕ) :
    A043545 n = if 2 ^ Nat.log 2 (n + 1) = n + 1 then 0 else 1 := by
  rw [A043545, A043545.P6199121594405564387.a, SequenceMachineLib.memo_apply, a036987_eq]
  split_ifs <;> norm_num

private lemma log2_div_two {n : ℕ} (hn : 2 ≤ n) : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  have h1 : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : n / 2 < 2 ^ (Nat.log 2 (n / 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / 2)
  constructor <;> simp only [pow_succ] <;> omega

private lemma log2_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log 2 n := by
  have h := Nat.log_mono_right (b := 2) hn
  have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
  omega

private lemma a053644_p_eq (n : ℕ) :
    A053644.P1707366427427647095.a n = if n = 0 then 0 else 2 ^ Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [A053644.P1707366427427647095.a, SequenceMachineLib.rec_of_lt]
    | 1 => simp [A053644.P1707366427427647095.a, SequenceMachineLib.rec_of_lt]
    | n + 2 =>
      rw [A053644.P1707366427427647095.a, SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      rw [floor_div_two]
      have hlt : (n + 2) / 2 < n + 2 := by omega
      have hne : (n + 2) / 2 ≠ 0 := by omega
      simp only [hlt, ↓reduceIte]
      change A053644.P1707366427427647095.a ((n + 2) / 2) * 2 = 2 ^ Nat.log 2 (n + 2)
      rw [ih _ hlt]
      simp only [hne, ↓reduceIte]
      rw [log2_div_two (show 2 ≤ n + 2 by omega), pow_succ]

private lemma a053644_eq (n : ℕ) :
    A053644 n = if n = 0 then 0 else (2 ^ Nat.log 2 n : ℤ) := by
  rw [A053644, a053644_p_eq]
  split_ifs <;> simp

private lemma log2_eq_of_bounds {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    Nat.log 2 n = k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  exact ⟨h1, h2⟩

private lemma a079559_zero : A079559 0 = 1 := by
  simp [A079559, A079559.P6833565121082423031.a, SequenceMachineLib.rec_of_lt]

private lemma a079559_step {n : ℕ} (hn : 1 ≤ n) :
    A079559 n = A043545 (n + 1) *
      (if ((n + 1 : ℤ) - A053644 (n + 1)).toNat < n
       then A079559 ((n + 1 : ℤ) - A053644 (n + 1)).toNat
       else 0) := by
  rw [A079559, A079559.P6833565121082423031.a, SequenceMachineLib.rec_of_le _ _ (by simpa)]
  rfl

private lemma a079559_block (k r : ℕ) (hk : 1 ≤ k) (hr : r < 2 ^ k - 1) :
    A079559 (2 ^ k - 1 + r) = A079559 r := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hn : 1 ≤ 2 ^ k - 1 + r := by omega
  rw [a079559_step hn]
  have hlog1 : Nat.log 2 (2 ^ k - 1 + r + 1) = k :=
    log2_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  have hlog2 : Nat.log 2 (2 ^ k - 1 + r + 1 + 1) = k :=
    log2_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  have h43 : A043545 (2 ^ k - 1 + r + 1) = 1 := by
    rw [a043545_eq, hlog2]
    have hne : 2 ^ k ≠ 2 ^ k - 1 + r + 1 + 1 := by omega
    simp [hne]
  have h53 : A053644 (2 ^ k - 1 + r + 1) = (2 ^ k : ℤ) := by
    rw [a053644_eq]
    simp only [show 2 ^ k - 1 + r + 1 ≠ 0 by omega, ↓reduceIte, hlog1]
  rw [h43, h53, one_mul]
  have hidx' : ((2 ^ k - 1 + r : ℕ) : ℤ) + 1 - (2 ^ k : ℤ) = (r : ℤ) := by
    have hnat : (2 ^ k - 1 + r) + 1 = 2 ^ k + r := by omega
    have hcast : ((2 ^ k - 1 + r : ℕ) : ℤ) + 1 = (2 ^ k : ℤ) + (r : ℤ) := by
      exact_mod_cast hnat
    omega
  rw [hidx', Int.toNat_natCast]
  simp [show r < 2 ^ k - 1 + r by omega]

private lemma a079559_end (k : ℕ) (hk : 1 ≤ k) :
    A079559 (2 ^ (k + 1) - 2) = 0 := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hp' : 4 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [a079559_step (by omega)]
  have h43 : A043545 (2 ^ (k + 1) - 2 + 1) = 0 := by
    rw [a043545_eq]
    have heq : 2 ^ (k + 1) - 2 + 1 + 1 = 2 ^ (k + 1) := by omega
    rw [heq, Nat.log_pow (by norm_num)]
    simp
  rw [h43, zero_mul]

private lemma a079559_zero_or_one (n : ℕ) : A079559 n = 0 ∨ A079559 n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; right; exact a079559_zero
    · set k := Nat.log 2 (n + 1) with hk_def
      have hk1 : 1 ≤ k := log2_ge_one (by omega)
      have hle : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      by_cases hend : n + 1 = 2 ^ (k + 1) - 1
      · left
        have : n = 2 ^ (k + 1) - 2 := by omega
        rw [this]; exact a079559_end k hk1
      · set r := n + 1 - 2 ^ k
        have hr : r < 2 ^ k - 1 := by omega
        have hn_eq : n = 2 ^ k - 1 + r := by omega
        rw [hn_eq, a079559_block k r hk1 hr]
        exact ih r (by omega)

private noncomputable def s (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (A079559 j).toNat

private lemma s_cast (n : ℕ) : (s n : ℤ) = ∑ j ∈ Finset.range n, A079559 j := by
  rw [s, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases a079559_zero_or_one j with h | h <;> simp [h]

private lemma s_zero : s 0 = 0 := by simp [s]

private lemma s_succ (n : ℕ) : s (n + 1) = s n + (A079559 n).toNat := by
  rw [s, s, Finset.sum_range_succ]

private lemma s_one : s 1 = 1 := by
  rw [s_succ, s_zero, a079559_zero]; norm_num

private lemma s_mono : Monotone s := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [s_succ]; omega

private lemma s_le (n : ℕ) : s n ≤ n := by
  induction n with
  | zero => simp [s_zero]
  | succ n ih =>
    rw [s_succ]
    rcases a079559_zero_or_one n with h | h <;> simp [h] <;> omega

private lemma s_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ s n := by
  calc 1 = s 1 := s_one.symm
    _ ≤ s n := s_mono hn

private lemma z_mono {a b : ℕ} (hab : a ≤ b) : a - s a ≤ b - s b := by
  induction hab with
  | refl => exact le_rfl
  | step h ih =>
    rename_i m
    rw [s_succ]
    have hsm : s m ≤ m := s_le m
    rcases a079559_zero_or_one m with hm | hm <;> rw [hm] <;> norm_num <;> omega

private lemma s_block_sum (k m : ℕ) (hk : 1 ≤ k) (hm : m ≤ 2 ^ k - 1) :
    s (2 ^ k - 1 + m) = s (2 ^ k - 1) + s m := by
  induction m with
  | zero => simp [s_zero]
  | succ m ih =>
    rw [show 2 ^ k - 1 + (m + 1) = (2 ^ k - 1 + m) + 1 by omega, s_succ, ih (by omega),
        a079559_block k m hk (by omega), s_succ, add_assoc]

private lemma s_pow_sub_one (k : ℕ) (hk : 1 ≤ k) : s (2 ^ k - 1) = 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using s_one
  | succ k hk ih =>
    have hp : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h1 : 2 ^ (k + 1) - 1 = (2 ^ (k + 1) - 2) + 1 := by rw [pow_succ]; omega
    have h2 : 2 ^ (k + 1) - 2 = 2 ^ k - 1 + (2 ^ k - 1) := by rw [pow_succ]; omega
    rw [h1, s_succ, a079559_end k hk]
    simp only [Int.toNat_zero, add_zero]
    rw [h2, s_block_sum k (2 ^ k - 1) hk le_rfl, ih]
    have : k - 1 + 1 = k := by omega
    conv_rhs => rw [Nat.add_sub_cancel, ← this, pow_succ]
    ring

private lemma s_pow_add (k r : ℕ) (hk : 1 ≤ k) (hr : r < 2 ^ k - 1) :
    s (2 ^ k + r) = 2 ^ (k - 1) + s (r + 1) := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [show 2 ^ k + r = 2 ^ k - 1 + (r + 1) by omega,
      s_block_sum k (r + 1) hk (by omega), s_pow_sub_one k hk]

private lemma s_pow (k : ℕ) (hk : 1 ≤ k) : s (2 ^ k) = 2 ^ (k - 1) + 1 := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have := s_pow_add k 0 hk (by omega)
  simpa [s_one] using this

private lemma s_pow_sub_two (k : ℕ) (hk : 1 ≤ k) : s (2 ^ (k + 1) - 2) = 2 ^ k := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h1 : 2 ^ (k + 1) - 1 = (2 ^ (k + 1) - 2) + 1 := by rw [pow_succ]; omega
  have hs := s_pow_sub_one (k + 1) (by omega)
  rw [Nat.add_sub_cancel, h1, s_succ, a079559_end k hk] at hs
  simpa using hs

private lemma s_pow_sub_three (k : ℕ) (hk : 2 ≤ k) : s (2 ^ (k + 1) - 3) = 2 ^ k := by
  have hp : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h1 : 2 ^ (k + 1) - 3 = 2 ^ k + (2 ^ k - 3) := by rw [pow_succ]; omega
  rw [h1, s_pow_add k (2 ^ k - 3) (by omega) (by omega)]
  have h2 : 2 ^ k - 3 + 1 = 2 ^ ((k - 1) + 1) - 2 := by rw [show k - 1 + 1 = k by omega]; omega
  rw [h2, s_pow_sub_two (k - 1) (by omega)]
  have : (k - 1) + 1 = k := by omega
  conv_rhs => rw [← this, pow_succ]
  ring

private lemma a046699_p_eq_s (n : ℕ) (hn : 1 ≤ n) :
    A046699.P9378092664418736944.a n = s n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => simp [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_lt, s_one]
    | 2 =>
      rw [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_le _ _ (by simp)]
      have h0 : A046699.P9378092664418736944.a 0 = 1 := by
        simp [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_lt]
      have h1 : A046699.P9378092664418736944.a 1 = 1 := by
        simp [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_lt]
      change (if 2 - (if 1 < 2 then A046699.P9378092664418736944.a 1 else 0) < 2
              then A046699.P9378092664418736944.a (2 - (if 1 < 2 then A046699.P9378092664418736944.a 1 else 0)) else 0)
           + (if ((2 : ℤ) - 1 - (if 0 < 2 then A046699.P9378092664418736944.a 0 else 0)).toNat < 2
              then A046699.P9378092664418736944.a (((2 : ℤ) - 1 - (if 0 < 2 then A046699.P9378092664418736944.a 0 else 0)).toNat) else 0)
           = s 2
      have hb1 : A079559 1 = 1 := by simpa [a079559_zero] using a079559_block 1 0 (by norm_num) (by norm_num)
      rw [s_succ, s_one, hb1]
      simp only [show 1 < 2 by norm_num, show 0 < 2 by norm_num, ↓reduceIte]
      rw [h0, h1]
      norm_num
      rw [h1, h0]
    | 3 =>
      have hb1 : A079559 1 = 1 := by simpa [a079559_zero] using a079559_block 1 0 (by norm_num) (by norm_num)
      have h2s : s 2 = 2 := by rw [s_succ, s_one, hb1]; norm_num
      have h3s : s 3 = 2 := by
        rw [s_succ, h2s, show A079559 2 = 0 from a079559_end 1 (by norm_num)]
        norm_num
      rw [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_le _ _ (by simp)]
      have h1 : A046699.P9378092664418736944.a 1 = 1 := by rw [ih 1 (by omega) (by omega), s_one]
      have h2 : A046699.P9378092664418736944.a 2 = 2 := by rw [ih 2 (by omega) (by omega), h2s]
      simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, show 2 < 3 by omega,
        show 1 < 3 by omega, ↓reduceIte]
      change (if 3 - A046699.P9378092664418736944.a 2 < 3
              then A046699.P9378092664418736944.a (3 - A046699.P9378092664418736944.a 2) else 0)
           + (if ((3 : ℤ) - 1 - A046699.P9378092664418736944.a 1).toNat < 3
              then A046699.P9378092664418736944.a (((3 : ℤ) - 1 - A046699.P9378092664418736944.a 1).toNat) else 0)
           = s 3
      rw [h1, h2, h3s]
      norm_num
      rw [h1]
    | n + 4 =>
      set N := n + 4 with hN_def
      have hrec : A046699.P9378092664418736944.a N =
          s (N - s (N - 1)) + s (N - 1 - s (N - 2)) := by
        rw [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
        simp only [show N - 1 < N by omega, show N - 2 < N by omega, ↓reduceIte]
        have ha1 : A046699.P9378092664418736944.a (N - 1) = s (N - 1) :=
          ih (N - 1) (by omega) (by omega)
        have ha2 : A046699.P9378092664418736944.a (N - 2) = s (N - 2) :=
          ih (N - 2) (by omega) (by omega)
        have h1_pos : 1 ≤ s (N - 1) := s_pos (by omega)
        have h2_pos : 1 ≤ s (N - 2) := s_pos (by omega)
        have h1_le : s (N - 1) ≤ N - 1 := s_le (N - 1)
        have h2_le : s (N - 2) ≤ N - 2 := s_le (N - 2)
        have hi1 : N - s (N - 1) < N := by omega
        have hi1_pos : 1 ≤ N - s (N - 1) := by omega
        have hi2_eq : ((N : ℤ) - 1 - (s (N - 2) : ℤ)).toNat = N - 1 - s (N - 2) := by omega
        have hi2 : N - 1 - s (N - 2) < N := by omega
        have hi2_pos : 1 ≤ N - 1 - s (N - 2) := by omega
        change (if N - A046699.P9378092664418736944.a (N - 1) < N
                then A046699.P9378092664418736944.a (N - A046699.P9378092664418736944.a (N - 1)) else 0)
             + (if ((N : ℤ) - 1 - (A046699.P9378092664418736944.a (N - 2) : ℤ)).toNat < N
                then A046699.P9378092664418736944.a (((N : ℤ) - 1 - (A046699.P9378092664418736944.a (N - 2) : ℤ)).toNat) else 0)
             = _
        rw [ha1, ha2, hi2_eq]
        simp only [hi1, hi2, ↓reduceIte]
        rw [ih _ hi1 hi1_pos, ih _ hi2 hi2_pos]
      rw [hrec]
      set k := Nat.log 2 N with hk_def
      have hk2 : 2 ≤ k := by
        calc 2 = Nat.log 2 (2 ^ 2) := by rw [Nat.log_pow (by norm_num)]
          _ ≤ Nat.log 2 N := Nat.log_mono_right (by norm_num; omega)
      have hle : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have hpk : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      have hpkm1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have hpkm2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        ring
      set r := N - 2 ^ k with hr_def
      have hN_eq : N = 2 ^ k + r := by omega
      have hr_lt : r < 2 ^ k := by rw [pow_succ] at hlt; omega
      by_cases hr0 : r = 0
      · -- N = 2 ^ k
        have hN : N = 2 ^ k := by omega
        rw [hN]
        have hs1 : s (2 ^ k - 1) = 2 ^ (k - 1) := s_pow_sub_one k (by omega)
        have hs2 : s (2 ^ k - 2) = 2 ^ (k - 1) := by
          have := s_pow_sub_two (k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        rw [hs1, hs2]
        have hi1 : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by omega
        have hi2 : 2 ^ k - 1 - 2 ^ (k - 1) = 2 ^ (k - 1) - 1 := by omega
        rw [hi1, hi2, s_pow (k - 1) (by omega), s_pow_sub_one (k - 1) (by omega),
            s_pow k (by omega), show k - 1 - 1 = k - 2 by omega]
        omega
      · by_cases hr1 : r = 1
        · -- N = 2 ^ k + 1
          have hN : N = 2 ^ k + 1 := by omega
          rw [hN]
          rw [show 2 ^ k + 1 - 1 = 2 ^ k by omega, show 2 ^ k + 1 - 2 = 2 ^ k - 1 by omega]
          rw [s_pow k (by omega), s_pow_sub_one k (by omega)]
          have hi1 : 2 ^ k + 1 - (2 ^ (k - 1) + 1) = 2 ^ (k - 1) := by omega
          have hi2 : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by omega
          rw [hi1, hi2, s_pow (k - 1) (by omega), s_pow_add k 1 (by omega) (by omega),
              show k - 1 - 1 = k - 2 by omega]
          have hs2 : s 2 = 2 := by
            rw [s_succ, s_one, show A079559 1 = 1 from by simpa [a079559_zero] using a079559_block 1 0 (by norm_num) (by norm_num)]
            norm_num
          rw [hs2]
          omega
        · by_cases hrend : r = 2 ^ k - 1
          · -- N = 2 ^ (k + 1) - 1
            have hN : N = 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
            rw [hN]
            have h1 : 2 ^ (k + 1) - 1 - 1 = 2 ^ (k + 1) - 2 := by omega
            have h2 : 2 ^ (k + 1) - 1 - 2 = 2 ^ (k + 1) - 3 := by omega
            rw [h1, h2, s_pow_sub_two k (by omega), s_pow_sub_three k hk2]
            have hi1 : 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 := by rw [pow_succ]; omega
            have hi2 : 2 ^ (k + 1) - 2 - 2 ^ k = 2 ^ k - 2 := by rw [pow_succ]; omega
            rw [hi1, hi2, s_pow_sub_one k (by omega)]
            have hsk2 : s (2 ^ k - 2) = 2 ^ (k - 1) := by
              have := s_pow_sub_two (k - 1) (by omega)
              rwa [show k - 1 + 1 = k by omega] at this
            rw [hsk2, s_pow_sub_one (k + 1) (by omega), Nat.add_sub_cancel]
            omega
          · -- 2 ≤ r ≤ 2 ^ k - 2
            have hr_ge : 2 ≤ r := by omega
            have hr_le : r ≤ 2 ^ k - 2 := by omega
            rw [hN_eq]
            have hs1 : s (2 ^ k + r - 1) = 2 ^ (k - 1) + s r := by
              rw [show 2 ^ k + r - 1 = 2 ^ k + (r - 1) by omega,
                  s_pow_add k (r - 1) (by omega) (by omega),
                  show r - 1 + 1 = r by omega]
            have hs2 : s (2 ^ k + r - 2) = 2 ^ (k - 1) + s (r - 1) := by
              rw [show 2 ^ k + r - 2 = 2 ^ k + (r - 2) by omega,
                  s_pow_add k (r - 2) (by omega) (by omega),
                  show r - 2 + 1 = r - 1 by omega]
            rw [hs1, hs2]
            have hi1_eq : 2 ^ k + r - (2 ^ (k - 1) + s r) = 2 ^ (k - 1) + (r - s r) := by
              have := s_le r; omega
            have hi2_eq : 2 ^ k + r - 1 - (2 ^ (k - 1) + s (r - 1)) = 2 ^ (k - 1) + (r - 1 - s (r - 1)) := by
              have := s_le (r - 1); omega
            have hzk2 : 2 ^ k - 2 - s (2 ^ k - 2) = 2 ^ (k - 1) - 2 := by
              have hsk2 : s (2 ^ k - 2) = 2 ^ (k - 1) := by
                have := s_pow_sub_two (k - 1) (by omega)
                rwa [show k - 1 + 1 = k by omega] at this
              omega
            have hzr_lt : r - s r < 2 ^ (k - 1) - 1 := by
              have := z_mono hr_le; omega
            have hzr1_lt : r - 1 - s (r - 1) < 2 ^ (k - 1) - 1 := by
              have := z_mono (show r - 1 ≤ r by omega); omega
            rw [hi1_eq, hi2_eq,
                s_pow_add (k - 1) (r - s r) (by omega) hzr_lt,
                s_pow_add (k - 1) (r - 1 - s (r - 1)) (by omega) hzr1_lt,
                s_pow_add k r (by omega) (by omega)]
            -- Apply IH to r + 1
            have hih_r := ih (r + 1) (by omega) (by omega)
            rw [A046699.P9378092664418736944.a, SequenceMachineLib.rec_of_le _ _ (by simp; omega)] at hih_r
            simp only [show r + 1 - 1 = r by omega, show r + 1 - 2 = r - 1 by omega,
              show r < r + 1 by omega, show r - 1 < r + 1 by omega, ↓reduceIte] at hih_r
            have ha_r : A046699.P9378092664418736944.a r = s r :=
              ih r (by omega) (by omega)
            have ha_r1 : A046699.P9378092664418736944.a (r - 1) = s (r - 1) :=
              ih (r - 1) (by omega) (by omega)
            have hsr_pos : 1 ≤ s r := s_pos (by omega)
            have hsr1_pos : 1 ≤ s (r - 1) := s_pos (by omega)
            have hsr_le : s r ≤ r := s_le r
            have hsr1_le : s (r - 1) ≤ r - 1 := s_le (r - 1)
            have hj1 : r + 1 - s r < r + 1 := by omega
            have hj1_pos : 1 ≤ r + 1 - s r := by omega
            have hj2_eq : ((r + 1 : ℕ) : ℤ) - 1 - (s (r - 1) : ℤ) = ((r - s (r - 1) : ℕ) : ℤ) := by omega
            have hj2 : r - s (r - 1) < r + 1 := by omega
            have hj2_pos : 1 ≤ r - s (r - 1) := by omega
            have hih_step :
                s (r + 1 - s r) + s (r - s (r - 1)) = s (r + 1) := by
              change (if r + 1 - A046699.P9378092664418736944.a r < r + 1
                      then A046699.P9378092664418736944.a (r + 1 - A046699.P9378092664418736944.a r) else 0)
                   + (if (((r + 1 : ℕ) : ℤ) - 1 - (A046699.P9378092664418736944.a (r - 1) : ℤ)).toNat < r + 1
                      then A046699.P9378092664418736944.a (((r + 1 : ℕ) : ℤ) - 1 - (A046699.P9378092664418736944.a (r - 1) : ℤ)).toNat else 0)
                   = s (r + 1) at hih_r
              rw [ha_r, ha_r1, hj2_eq, Int.toNat_natCast] at hih_r
              simp only [hj1, hj2, ↓reduceIte] at hih_r
              rwa [ih _ (by omega) hj1_pos, ih _ (by omega) hj2_pos] at hih_r
            have h1_eq : r - s r + 1 = r + 1 - s r := by omega
            have h2_eq : r - 1 - s (r - 1) + 1 = r - s (r - 1) := by omega
            rw [h1_eq, h2_eq, show k - 1 - 1 = k - 2 by omega]
            omega

private lemma a046699_eq (n : ℕ) : A046699 (n + 2) = (s (n + 1) : ℤ) := by
  rw [A046699, show n + 2 - 1 = n + 1 by omega, a046699_p_eq_s (n + 1) (by omega)]

private lemma a213724_eq (n : ℕ) :
    A213724 n = A079559 n * (2 * (s (n + 1) : ℤ) - 1) := by
  rw [A213724, A213724.P12963400970453454858.a, SequenceMachineLib.memo_apply]
  have hf1_eq : ∀ m, A213724.P12963400970453454858.f1 m = (s m : ℤ) ^ 2 := by
    intro m
    rw [A213724.P12963400970453454858.f1, SequenceMachineLib.memo_apply]
    have hsum : ∑ j ∈ Finset.range (m + 1), A213724.P12963400970453454858.f2 j = (s m : ℤ) + 1 := by
      rw [Finset.sum_range_succ']
      have h0 : A213724.P12963400970453454858.f2 0 = 1 := by
        rw [A213724.P12963400970453454858.f2, SequenceMachineLib.memo_apply]
        have : |(1 : ℤ) - ((0 : ℕ) : ℤ)|.toNat = 1 := by decide
        rw [this]
        simpa [a079559_zero] using a079559_block 1 0 (by norm_num) (by norm_num)
      rw [h0, s_cast]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [A213724.P12963400970453454858.f2, SequenceMachineLib.memo_apply]
      congr 1
      have hsub : (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) := by omega
      rw [hsub, abs_neg, abs_of_nonneg (Int.natCast_nonneg j), Int.toNat_natCast]
    rw [hsum]; ring
  rw [hf1_eq (n + 1), hf1_eq n]
  have hs : (s (n + 1) : ℤ) = (s n : ℤ) + A079559 n := by
    rw [s_cast, s_cast, Finset.sum_range_succ]
  rcases a079559_zero_or_one n with hb | hb <;> rw [hs, hb] <;> ring

-- Popcount helper
private def pc (n : ℕ) : ℕ :=
  if n = 0 then 0 else pc (n / 2) + n % 2
termination_by n
decreasing_by omega

private lemma pc_zero : pc 0 = 0 := by rw [pc]; simp

private lemma pc_pos {n : ℕ} (hn : n ≠ 0) : pc n = pc (n / 2) + n % 2 := by
  rw [pc]; simp [hn]

private lemma pc_one : pc 1 = 1 := by rw [pc_pos (by omega)]; simp [pc_zero]

private lemma pc_succ_le (n : ℕ) : pc (n + 1) ≤ pc n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [pc_zero, pc_one]
    · by_cases he : n % 2 = 0
      · rw [pc_pos (by omega), pc_pos h0]
        have hd : (n + 1) / 2 = n / 2 := by omega
        have hm : (n + 1) % 2 = 1 := by omega
        rw [hd, hm]; omega
      · rw [pc_pos (by omega), pc_pos h0]
        have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        have hm : (n + 1) % 2 = 0 := by omega
        have hrec := ih (n / 2) (by omega)
        rw [hd, hm]; omega

private lemma pc_pow_add (k m : ℕ) (hm : m < 2 ^ k) : pc (2 ^ k + m) = 1 + pc m := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; simp [pc_zero, pc_one]
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    rw [pc_pos (by omega)]
    by_cases hm0 : m = 0
    · subst hm0
      have hd : (2 ^ (k + 1) + 0) / 2 = 2 ^ k + 0 := by rw [pow_succ]; omega
      have hmod : (2 ^ (k + 1) + 0) % 2 = 0 := by rw [pow_succ]; omega
      rw [hd, hmod, ih 0 hp, pc_zero]
    · rw [pc_pos hm0]
      have hd : (2 ^ (k + 1) + m) / 2 = 2 ^ k + m / 2 := by rw [pow_succ]; omega
      have hmod : (2 ^ (k + 1) + m) % 2 = m % 2 := by rw [pow_succ]; omega
      rw [hd, hmod, ih (m / 2) (by rw [pow_succ] at hm; omega)]
      omega

private lemma pc_pow (k : ℕ) : pc (2 ^ k) = 1 := by
  simpa [pc_zero] using pc_pow_add k 0 (by positivity)

private lemma pc_pow_sub_one (k : ℕ) : pc (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [pc_zero]
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pc_pos (by rw [pow_succ]; omega)]
    have hd : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [pow_succ]; omega
    have hm : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    rw [hd, hm, ih]

private lemma f1_formula {n : ℕ} (hn : 1 ≤ n) :
    A213724.P8261088376780802640.f1 n + pc n + 1 = 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [A213724.P8261088376780802640.f1, SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp [pc_one]
    | n + 2 =>
      rw [A213724.P8261088376780802640.f1, SequenceMachineLib.rec_of_le _ _ (by simp)]
      rw [floor_div_two]
      have hlt : (n + 2) / 2 < n + 2 := by omega
      have hpos : 1 ≤ (n + 2) / 2 := by omega
      simp only [hlt, ↓reduceIte]
      change A213724.P8261088376780802640.f1 ((n + 2) / 2) + (n + 2) + pc (n + 2) + 1 = 2 * (n + 2)
      have hrec := ih ((n + 2) / 2) hlt hpos
      rw [pc_pos (by omega)]
      omega

private lemma f1_zero : A213724.P8261088376780802640.f1 0 = 0 := by
  simp [A213724.P8261088376780802640.f1, SequenceMachineLib.rec_of_lt]

private lemma f1_one : A213724.P8261088376780802640.f1 1 = 0 := by
  simp [A213724.P8261088376780802640.f1, SequenceMachineLib.rec_of_lt]

private lemma f1_strictMono_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    A213724.P8261088376780802640.f1 a < A213724.P8261088376780802640.f1 b := by
  have step : ∀ m, 1 ≤ m → A213724.P8261088376780802640.f1 m < A213724.P8261088376780802640.f1 (m + 1) := by
    intro m hm
    have h1 := f1_formula hm
    have h2 := f1_formula (show 1 ≤ m + 1 by omega)
    have h3 := pc_succ_le m
    omega
  induction hab with
  | refl => exact step a ha
  | step h ih => exact lt_trans ih (step _ (le_trans ha (le_of_lt h)))

private lemma f1_pow (k : ℕ) :
    A213724.P8261088376780802640.f1 (2 ^ k) = 2 ^ (k + 1) - 2 := by
  have h := f1_formula (Nat.one_le_two_pow (n := k))
  rw [pc_pow] at h
  rw [pow_succ]; omega

private lemma f1_pow_sub_one (k : ℕ) (hk : 1 ≤ k) :
    A213724.P8261088376780802640.f1 (2 ^ k - 1) = 2 ^ (k + 1) - k - 3 := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h := f1_formula (show 1 ≤ 2 ^ k - 1 by omega)
  rw [pc_pow_sub_one] at h
  rw [pow_succ]; omega

private lemma f1_pow_add (k m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ k) :
    A213724.P8261088376780802640.f1 (2 ^ k + m) =
      (2 ^ (k + 1) - 1) + A213724.P8261088376780802640.f1 m := by
  have h1 := f1_formula (show 1 ≤ 2 ^ k + m by omega)
  have h2 := f1_formula hm1
  rw [pc_pow_add k m hm2] at h1
  have hp : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at hp ⊢
  omega

private def miss (x : ℕ) : Prop :=
  ∀ j, A213724.P8261088376780802640.f1 j ≠ x

private lemma miss_zero : ¬ miss 0 := fun h => h 0 f1_zero

private lemma miss_one : miss 1 := by
  intro j hj
  match j with
  | 0 => rw [f1_zero] at hj; omega
  | 1 => rw [f1_one] at hj; omega
  | j + 2 =>
    have hf2 : A213724.P8261088376780802640.f1 2 = 2 := by
      have := f1_pow 1; norm_num at this; exact this
    have hle : 2 ≤ A213724.P8261088376780802640.f1 (j + 2) := by
      by_cases h : j = 0
      · subst h; rw [hf2]
      · rw [← hf2]; exact le_of_lt (f1_strictMono_pos (by norm_num) (by omega))
    omega

private lemma miss_pow_sub_two (k : ℕ) : ¬ miss (2 ^ (k + 1) - 2) :=
  fun h => h (2 ^ k) (f1_pow k)

private lemma miss_end (k : ℕ) (hk : 1 ≤ k) : miss (2 ^ (k + 2) - 3) := by
  intro j hj
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hp1 : 4 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hp2 : 8 ≤ 2 ^ (k + 2) := by rw [pow_succ]; omega
  have hlo : A213724.P8261088376780802640.f1 (2 ^ (k + 1) - 1) < 2 ^ (k + 2) - 3 := by
    rw [f1_pow_sub_one (k + 1) (by omega), show k + 1 + 1 = k + 2 by ring]
    omega
  have hhi : 2 ^ (k + 2) - 3 < A213724.P8261088376780802640.f1 (2 ^ (k + 1)) := by
    rw [f1_pow (k + 1), show k + 1 + 1 = k + 2 by ring]
    omega
  by_cases hj0 : j = 0
  · subst hj0; rw [f1_zero] at hj; omega
  · by_cases hjle : j ≤ 2 ^ (k + 1) - 1
    · have : A213724.P8261088376780802640.f1 j ≤ A213724.P8261088376780802640.f1 (2 ^ (k + 1) - 1) := by
        rcases eq_or_lt_of_le hjle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (f1_strictMono_pos (by omega) hlt)
      omega
    · have : A213724.P8261088376780802640.f1 (2 ^ (k + 1)) ≤ A213724.P8261088376780802640.f1 j := by
        rcases eq_or_lt_of_le (show 2 ^ (k + 1) ≤ j by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (f1_strictMono_pos Nat.one_le_two_pow hlt)
      omega

private lemma miss_shift (k x : ℕ) (hk : 1 ≤ k) (hx : x < 2 ^ (k + 1) - 2) :
    miss ((2 ^ (k + 1) - 1) + x) ↔ miss x := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hp1 : 4 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hp2 : 8 ≤ 2 ^ (k + 2) := by rw [pow_succ]; omega
  constructor
  · intro h m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [f1_zero] at hm; subst hm
      refine h (2 ^ k + 1) ?_
      rw [f1_pow_add k 1 (by norm_num) (by omega), f1_one]
    · have hmlt : m < 2 ^ k := by
        by_contra hge
        push Not at hge
        have : A213724.P8261088376780802640.f1 (2 ^ k) ≤ A213724.P8261088376780802640.f1 m := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (f1_strictMono_pos Nat.one_le_two_pow hlt)
        rw [f1_pow] at this; omega
      refine h (2 ^ k + m) ?_
      rw [f1_pow_add k m (by omega) hmlt, hm]
  · intro h j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [f1_zero] at hj; omega
    · have hgt : 2 ^ k < j := by
        by_contra hle
        push Not at hle
        have : A213724.P8261088376780802640.f1 j ≤ A213724.P8261088376780802640.f1 (2 ^ k) := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (f1_strictMono_pos (by omega) hlt)
        rw [f1_pow] at this; omega
      have hlt : j < 2 ^ (k + 1) := by
        by_contra hge
        push Not at hge
        have : A213724.P8261088376780802640.f1 (2 ^ (k + 1)) ≤ A213724.P8261088376780802640.f1 j := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (f1_strictMono_pos Nat.one_le_two_pow hlt)
        rw [f1_pow] at this; omega
      have hj_eq : j = 2 ^ k + (j - 2 ^ k) := by omega
      rw [hj_eq, f1_pow_add k (j - 2 ^ k) (by omega) (by rw [pow_succ] at hlt; omega)] at hj
      exact h (j - 2 ^ k) (by omega)

-- Explicit block-recursive complement sequence
private def compN (n : ℕ) : ℕ :=
  if h0 : n = 0 then 1
  else
    let k := Nat.log 2 (n + 1)
    let r := n + 1 - 2 ^ k
    if r = 2 ^ k - 1 then 2 ^ (k + 2) - 3
    else (2 ^ (k + 1) - 1) + compN r
termination_by n
decreasing_by
  have hle : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hk1 : 1 ≤ Nat.log 2 (n + 1) := log2_ge_one (by omega)
  have hp : 2 ≤ 2 ^ Nat.log 2 (n + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Nat.log 2 (n + 1) := Nat.pow_le_pow_right (by norm_num) hk1
  omega

private lemma compN_zero : compN 0 = 1 := by rw [compN]; simp

private lemma compN_block (k r : ℕ) (hk : 1 ≤ k) (hr : r < 2 ^ k - 1) :
    compN (2 ^ k - 1 + r) = (2 ^ (k + 1) - 1) + compN r := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hne : 2 ^ k - 1 + r ≠ 0 := by omega
  have hlog : Nat.log 2 (2 ^ k - 1 + r + 1) = k :=
    log2_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  rw [compN]
  simp only [hne, ↓reduceDIte, hlog, show 2 ^ k - 1 + r + 1 - 2 ^ k = r by omega,
    show r ≠ 2 ^ k - 1 by omega, ↓reduceIte]

private lemma compN_end (k : ℕ) (hk : 1 ≤ k) :
    compN (2 ^ (k + 1) - 2) = 2 ^ (k + 2) - 3 := by
  have hp : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hne : 2 ^ (k + 1) - 2 ≠ 0 := by rw [pow_succ]; omega
  have hlog : Nat.log 2 (2 ^ (k + 1) - 2 + 1) = k :=
    log2_eq_of_bounds (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  rw [compN]
  simp only [hne, ↓reduceDIte, hlog]
  rw [show 2 ^ (k + 1) - 2 + 1 - 2 ^ k = 2 ^ k - 1 by rw [pow_succ]; omega]
  simp

private lemma compN_lt (k n : ℕ) (hk : 1 ≤ k) (hn : n < 2 ^ k - 1) :
    compN n < 2 ^ (k + 1) - 2 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [compN_zero]
      have : 4 ≤ 2 ^ (k + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · set j := Nat.log 2 (n + 1) with hj_def
      have hj1 : 1 ≤ j := log2_ge_one (by omega)
      have hle : 2 ^ j ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : n + 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have hjk : j + 1 ≤ k := by
        by_contra hgt
        push Not at hgt
        have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hpj : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      have hpow_le : 2 ^ (j + 2) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      by_cases hend : n + 1 = 2 ^ (j + 1) - 1
      · rw [show n = 2 ^ (j + 1) - 2 by omega, compN_end j hj1]
        omega
      · set r := n + 1 - 2 ^ j
        have hr : r < 2 ^ j - 1 := by omega
        rw [show n = 2 ^ j - 1 + r by omega, compN_block j r hj1 hr]
        have hih := ih r (by omega) j hj1 hr
        rw [show j + 2 = (j + 1) + 1 by ring, pow_succ] at hpow_le
        omega

private lemma compN_ge (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ^ k - 1 ≤ n) :
    2 ^ (k + 1) - 1 ≤ compN n := by
  set j := Nat.log 2 (n + 1) with hj_def
  have hkj : k ≤ j := by
    calc k = Nat.log 2 (2 ^ k) := by rw [Nat.log_pow (by norm_num)]
      _ ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  have hj1 : 1 ≤ j := by omega
  have hle : 2 ^ j ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : n + 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hpj : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hpow : 2 ^ (k + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hend : n + 1 = 2 ^ (j + 1) - 1
  · rw [show n = 2 ^ (j + 1) - 2 by omega, compN_end j hj1]
    have hpow2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [show j + 2 = (j + 1) + 1 by ring, pow_succ]; ring
    have hp1 : 4 ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    omega
  · set r := n + 1 - 2 ^ j
    rw [show n = 2 ^ j - 1 + r by omega, compN_block j r hj1 (by omega)]
    omega

private lemma compN_strictMono : StrictMono compN := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    have hb0 : b ≠ 0 := by omega
    set k := Nat.log 2 (b + 1) with hk_def
    have hk1 : 1 ≤ k := log2_ge_one (by omega)
    have hle : 2 ^ k ≤ b + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt : b + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (b + 1)
    have hpk : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    by_cases ha_lo : a < 2 ^ k - 1
    · have ha_lt : compN a < 2 ^ (k + 1) - 2 := compN_lt k a hk1 ha_lo
      have hb_ge : 2 ^ (k + 1) - 1 ≤ compN b := compN_ge k b hk1 (by omega)
      omega
    · have ha_eq : a = 2 ^ k - 1 + (a - (2 ^ k - 1)) := by omega
      have hrb : b + 1 - 2 ^ k < 2 ^ k := by rw [pow_succ] at hlt; omega
      have hra : a - (2 ^ k - 1) < b + 1 - 2 ^ k := by omega
      rw [ha_eq, compN_block k (a - (2 ^ k - 1)) hk1 (by omega)]
      by_cases hend : b + 1 = 2 ^ (k + 1) - 1
      · rw [show b = 2 ^ (k + 1) - 2 by omega, compN_end k hk1]
        have hlt_a := compN_lt k (a - (2 ^ k - 1)) hk1 (by omega)
        rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
        omega
      · rw [show b = 2 ^ k - 1 + (b + 1 - 2 ^ k) by omega,
            compN_block k (b + 1 - 2 ^ k) hk1 (by omega)]
        have := ih (b + 1 - 2 ^ k) (by omega) hra
        omega

private lemma miss_compN (n : ℕ) : miss (compN n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [compN_zero]; exact miss_one
    · set k := Nat.log 2 (n + 1) with hk_def
      have hk1 : 1 ≤ k := log2_ge_one (by omega)
      have hle : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have hpk : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      by_cases hend : n + 1 = 2 ^ (k + 1) - 1
      · rw [show n = 2 ^ (k + 1) - 2 by omega, compN_end k hk1]
        exact miss_end k hk1
      · set r := n + 1 - 2 ^ k
        rw [show n = 2 ^ k - 1 + r by omega, compN_block k r hk1 (by omega)]
        exact (miss_shift k (compN r) hk1 (compN_lt k r hk1 (by omega))).mpr (ih r (by omega))

private lemma exists_compN_of_miss (x : ℕ) (hx : miss x) : ∃ n, compN n = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    match x with
    | 0 => exact absurd hx miss_zero
    | 1 => exact ⟨0, compN_zero⟩
    | x + 2 =>
      set X := x + 2 with hX_def
      have hlog_ge : 2 ≤ Nat.log 2 (X + 2) := by
        calc 2 = Nat.log 2 (2 ^ 2) := by rw [Nat.log_pow (by norm_num)]
          _ ≤ Nat.log 2 (X + 2) := Nat.log_mono_right (by norm_num; omega)
      set k := Nat.log 2 (X + 2) - 1 with hk_def
      have hk1 : 1 ≤ k := by omega
      have hle : 2 ^ (k + 1) ≤ X + 2 := by
        rw [show k + 1 = Nat.log 2 (X + 2) by omega]
        exact Nat.pow_log_le_self 2 (by omega)
      have hlt : X + 2 < 2 ^ (k + 2) := by
        rw [show k + 2 = Nat.log 2 (X + 2) + 1 by omega]
        exact Nat.lt_pow_succ_log_self (by norm_num) (X + 2)
      have hpk : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      have hpk1 : 4 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
      by_cases hlow : X = 2 ^ (k + 1) - 2
      · rw [hlow] at hx; exact absurd hx (miss_pow_sub_two k)
      · by_cases hhigh : X = 2 ^ (k + 2) - 3
        · exact ⟨2 ^ (k + 1) - 2, by rw [compN_end k hk1, hhigh]⟩
        · set y := X - (2 ^ (k + 1) - 1)
          have hX_eq : X = (2 ^ (k + 1) - 1) + y := by omega
          have hy_lt : y < 2 ^ (k + 1) - 2 := by
            have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]; ring
            omega
          have hmy : miss y := (miss_shift k y hk1 hy_lt).mp (hX_eq ▸ hx)
          rcases ih y (by omega) hmy with ⟨r, hr⟩
          have hr_lt : r < 2 ^ k - 1 := by
            by_contra hge
            push Not at hge
            have := compN_ge k r hk1 hge
            omega
          exact ⟨2 ^ k - 1 + r, by rw [compN_block k r hk1 hr_lt, hr, ← hX_eq]⟩

private lemma strictMono_eq_of_range_eq {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (h1 : ∀ m, ∃ j, f j = g m) (h2 : ∀ m, ∃ j, g j = f m) : ∀ n, f n = g n := by
  have hle : ∀ {p q : ℕ → ℕ}, StrictMono p → StrictMono q → (∀ m, ∃ j, p j = q m) →
      ∀ m, p m ≤ q m := by
    intro p q hp hq hsurj m
    induction m with
    | zero =>
      rcases hsurj 0 with ⟨j, hj⟩
      rw [← hj]
      exact hp.monotone (Nat.zero_le j)
    | succ m ih =>
      rcases hsurj (m + 1) with ⟨j, hj⟩
      have hlt : p m < p j := by rw [hj]; exact lt_of_le_of_lt ih (hq (Nat.lt_succ_self m))
      have hmj : m + 1 ≤ j := hp.lt_iff_lt.mp hlt
      rw [← hj]
      exact hp.monotone hmj
  intro n
  exact le_antisymm (hle hf hg h1 n) (hle hg hf h2 n)

private lemma nth_miss_eq_compN [DecidablePred miss] (n : ℕ) :
    SequenceMachineLib.nth miss n = compN n := by
  rw [SequenceMachineLib.nth_eq]
  have hinf : ({x | miss x}).Infinite := by
    have : Set.range compN = {x | miss x} := by
      ext x; exact ⟨fun ⟨k, hk⟩ => hk ▸ miss_compN k, exists_compN_of_miss x⟩
    rw [← this]
    exact Set.infinite_range_of_injective compN_strictMono.injective
  have hstrict_nth : StrictMono (Nat.nth miss) := Nat.nth_strictMono hinf
  refine strictMono_eq_of_range_eq hstrict_nth compN_strictMono ?_ ?_ n
  · intro m
    exact ⟨Nat.count miss (compN m), Nat.nth_count (miss_compN m)⟩
  · intro m
    exact exists_compN_of_miss _ (Nat.nth_mem_of_infinite hinf m)

private lemma a079559_compN (n : ℕ) : A079559 (compN n) = A079559 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [compN_zero, a079559_zero]
      simpa [a079559_zero] using a079559_block 1 0 (by norm_num) (by norm_num)
    · set k := Nat.log 2 (n + 1) with hk_def
      have hk1 : 1 ≤ k := log2_ge_one (by omega)
      have hle : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have hpk : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      by_cases hend : n + 1 = 2 ^ (k + 1) - 1
      · rw [show n = 2 ^ (k + 1) - 2 by omega, compN_end k hk1]
        have heq : 2 ^ (k + 2) - 3 = 2 ^ (k + 1) - 1 + (2 ^ (k + 1) - 2) := by
          rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]; omega
        rw [heq, a079559_block (k + 1) (2 ^ (k + 1) - 2) (by omega) (by omega)]
      · set r := n + 1 - 2 ^ k
        rw [show n = 2 ^ k - 1 + r by omega, compN_block k r hk1 (by omega)]
        rw [a079559_block (k + 1) (compN r) (by omega) (by have := compN_lt k r hk1 (by omega); omega)]
        rw [a079559_block k r hk1 (by omega)]
        exact ih r (by omega)

private lemma s_compN_succ (n : ℕ) : s (compN n + 1) = 2 * s (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [compN_zero, s_one, s_succ, s_one]
      have hb1 : A079559 1 = 1 := by
        simpa [a079559_zero] using a079559_block 1 0 (by norm_num) (by norm_num)
      rw [hb1]; norm_num
    · set k := Nat.log 2 (n + 1) with hk_def
      have hk1 : 1 ≤ k := log2_ge_one (by omega)
      have hle : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have hpk : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      by_cases hend : n + 1 = 2 ^ (k + 1) - 1
      · rw [show n = 2 ^ (k + 1) - 2 by omega, compN_end k hk1]
        have h1 : 2 ^ (k + 2) - 3 + 1 = 2 ^ (k + 2) - 2 := by
          rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]; omega
        have h2 : 2 ^ (k + 1) - 2 + 1 = 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
        rw [h1, h2, s_pow_sub_two (k + 1) (by omega), s_pow_sub_one (k + 1) (by omega),
            Nat.add_sub_cancel, pow_succ]
        ring
      · set r := n + 1 - 2 ^ k
        rw [show n = 2 ^ k - 1 + r by omega, compN_block k r hk1 (by omega)]
        have hcr : compN r < 2 ^ (k + 1) - 2 := compN_lt k r hk1 (by omega)
        rw [show 2 ^ (k + 1) - 1 + compN r + 1 = 2 ^ (k + 1) + compN r by rw [pow_succ]; omega]
        rw [s_pow_add (k + 1) (compN r) (by omega) (by omega), Nat.add_sub_cancel]
        rw [show 2 ^ k - 1 + r + 1 = 2 ^ k + r by omega]
        rw [s_pow_add k r hk1 (by omega)]
        rw [ih r (by omega)]
        have : (k - 1) + 1 = k := by omega
        conv_lhs => rw [← this, pow_succ]
        ring

end A213724.P8261088376780802640.Proof

open Classical in
theorem A213724.P8261088376780802640.correct : A213724.P8261088376780802640.Spec := by
  intro n
  rw [A213724.P8261088376780802640.a, SequenceMachineLib.memo_apply]
  change A213714 (SequenceMachineLib.nth A213724.P8261088376780802640.Proof.miss n) = A213724 n
  rw [A213724.P8261088376780802640.Proof.nth_miss_eq_compN]
  rw [A213714, A213714.P736048023233046129.a, SequenceMachineLib.memo_apply]
  rw [A213724.P8261088376780802640.Proof.a046699_eq]
  rw [A213724.P8261088376780802640.Proof.a079559_compN]
  rw [A213724.P8261088376780802640.Proof.s_compN_succ]
  rw [A213724.P8261088376780802640.Proof.a213724_eq]
  push_cast
  ring
