import Prog.A095.A0956
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SequenceMachineLib


/-! The canonical step is `a(1 OR (n-2)) + 2 a(n-2)`. `1 OR m` is `m+1` when `m` is even and `m`
when `m` is odd, so even terms add the previous term and odd terms triple two steps back. That
recurrence satisfies `a(n) = 5 a(n-2) - 6 a(n-4)`. -/

private theorem zero_lor (n : ℕ) : Nat.lor 0 n = n := by
  unfold Nat.lor
  rw [Nat.bitwise_zero_left]
  simp

private theorem lor_bit' (a : Bool) (m : ℕ) (b : Bool) (n : ℕ) :
    Nat.lor (Nat.bit a m) (Nat.bit b n) = Nat.bit (a || b) (Nat.lor m n) := by
  change (Nat.bit a m ||| Nat.bit b n) = Nat.bit (a || b) (m ||| n)
  exact Nat.lor_bit a m b n

private theorem lor_one_shift (j : ℕ) : Nat.lor 1 j = 2 * (j / 2) + 1 := by
  cases hb : j.bodd
  · conv_lhs =>
      rw [← Nat.bit_bodd_div2 j, hb]
      rw [show (1 : ℕ) = Nat.bit true 0 by simp [Nat.bit_val]]
      rw [lor_bit', zero_lor]
    have hor : (true || false) = true := by decide
    rw [hor, Nat.bit_val, Nat.div2_val]
    rfl
  · conv_lhs =>
      rw [← Nat.bit_bodd_div2 j, hb]
      rw [show (1 : ℕ) = Nat.bit true 0 by simp [Nat.bit_val]]
      rw [lor_bit', zero_lor]
    have hor : (true || true) = true := by decide
    rw [hor, Nat.bit_val, Nat.div2_val]
    rfl

private theorem lor_index (n : ℕ) (hn : 2 ≤ n) :
    (Int.lor 1 ((n : ℤ) - 2)).toNat = if Even n then n - 1 else n - 2 := by
  have hcast : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := (Nat.cast_sub hn).symm
  rw [hcast]
  have hlor : Int.lor (1 : ℤ) ((n - 2 : ℕ) : ℤ) = ((Nat.lor 1 (n - 2) : ℕ) : ℤ) := by
    simp [Int.lor]
  rw [hlor, Int.toNat_natCast, lor_one_shift]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (even_two_mul k)]
    have : (2 * k - 2) / 2 = k - 1 := by omega
    rw [this]
    omega
  · rw [if_neg (Nat.not_even_two_mul_add_one k)]
    have : (2 * k + 1 - 2) / 2 = k - 1 := by omega
    rw [this]
    omega

private theorem canon_ge (n : ℕ) (hn : 2 ≤ n) :
    A095698.P10922258953679555537.a n =
      A095698.P10922258953679555537.a (if Even n then n - 1 else n - 2) +
        2 * A095698.P10922258953679555537.a (n - 2) := by
  simp only [A095698.P10922258953679555537.a]
  rw [SequenceMachineLib.rec_of_le _ _ hn]
  have hidx := lor_index n hn
  have h1 : (Int.lor 1 ((n : ℤ) - 2)).toNat < n := by
    rw [hidx]
    by_cases h : Even n <;> simp [h] <;> omega
  have h2 : n - 2 < n := by omega
  rw [hidx] at h1
  rw [hidx]
  simp only [h1, h2, ↓reduceIte]

private theorem canon_even (k : ℕ) (hk : 1 ≤ k) :
    A095698.P10922258953679555537.a (2 * k) =
      A095698.P10922258953679555537.a (2 * k - 1) +
        2 * A095698.P10922258953679555537.a (2 * k - 2) := by
  rw [canon_ge (2 * k) (by omega), if_pos (even_two_mul k)]

private theorem canon_odd (k : ℕ) (hk : 1 ≤ k) :
    A095698.P10922258953679555537.a (2 * k + 1) =
      3 * A095698.P10922258953679555537.a (2 * k - 1) := by
  rw [canon_ge (2 * k + 1) (by omega), if_neg (Nat.not_even_two_mul_add_one k)]
  have hsub : 2 * k + 1 - 2 = 2 * k - 1 := by omega
  rw [hsub]
  ring

private theorem canon_sum (n : ℕ) (hn : 4 ≤ n) :
    A095698.P10922258953679555537.a n + 6 * A095698.P10922258953679555537.a (n - 4) =
      5 * A095698.P10922258953679555537.a (n - 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    have hodd := canon_odd (k - 1) (by omega)
    have heven := canon_even (k - 1) (by omega)
    have htop := canon_even k (by omega)
    have hidx1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    have hidx2 : 2 * (k - 1) - 1 = 2 * k - 3 := by omega
    have hidx3 : 2 * (k - 1) = 2 * k - 2 := by omega
    have hidx4 : 2 * (k - 1) - 2 = 2 * k - 4 := by omega
    rw [hidx1, hidx2] at hodd
    rw [hidx4, hidx2, hidx3] at heven
    omega
  · have htop := canon_odd k (by omega)
    have hprev := canon_odd (k - 1) (by omega)
    have hidx1 : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    have hidx2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    have hidx3 : 2 * (k - 1) - 1 = 2 * k - 3 := by omega
    have hidx4 : 2 * k + 1 - 4 = 2 * k - 3 := by omega
    rw [hidx2, hidx3] at hprev
    rw [hidx1, hidx4]
    omega

private theorem closed (n : ℕ) :
    A095698.P3561111622615662912.a n = (A095698.P10922258953679555537.a n : ℤ) := by
  set c : ℕ → ℕ := A095698.P10922258953679555537.a with hc
  set lin : ℕ → ℤ := A095698.P3561111622615662912.a with hlin
  have c0 : c 0 = 1 := by
    rw [hc, A095698.P10922258953679555537.a, rec_of_lt _ _ (by simp)]
    rfl
  have c1 : c 1 = 2 := by
    rw [hc, A095698.P10922258953679555537.a, rec_of_lt _ _ (by simp)]
    rfl
  have c2 : c 2 = 4 := by
    have h := canon_even 1 (by omega)
    have e0 : 2 * 1 - 2 = 0 := by decide
    have e1 : 2 * 1 - 1 = 1 := by decide
    have e2 : (2 : ℕ) = 2 * 1 := by decide
    rw [e0, e1, ← e2] at h
    rw [← hc] at h
    rw [h, c0, c1]
  have c3 : c 3 = 6 := by
    have h := canon_odd 1 (by omega)
    have e1 : 2 * 1 - 1 = 1 := by decide
    have e3 : 2 * 1 + 1 = 3 := by decide
    rw [e1, e3] at h
    rw [← hc] at h
    rw [h, c1]
  have l0 : lin 0 = 1 := by
    rw [hlin, A095698.P3561111622615662912.a, rec_of_lt _ _ (by simp)]
    rfl
  have l1 : lin 1 = 2 := by
    rw [hlin, A095698.P3561111622615662912.a, rec_of_lt _ _ (by simp)]
    rfl
  have l2 : lin 2 = 4 := by
    rw [hlin, A095698.P3561111622615662912.a, rec_of_lt _ _ (by simp)]
    rfl
  have l3 : lin 3 = 6 := by
    rw [hlin, A095698.P3561111622615662912.a, rec_of_lt _ _ (by simp)]
    rfl
  have lstep : ∀ n, 4 ≤ n → lin n = 5 * lin (n - 2) - 6 * lin (n - 4) := by
    intro n hn
    rw [hlin, A095698.P3561111622615662912.a, rec_of_le _ _ (by simp; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n
      · rw [l0, c0]; rfl
      · rw [l1, c1]; rfl
      · rw [l2, c2]; rfl
      · rw [l3, c3]; rfl
    · rw [lstep n hn, ih (n - 2) (by omega), ih (n - 4) (by omega)]
      have hsum := canon_sum n hn
      rw [← hc] at hsum
      have hZ : (c n : ℤ) + 6 * (c (n - 4) : ℤ) = 5 * (c (n - 2) : ℤ) := by
        exact_mod_cast hsum
      linarith

theorem A095698.P3561111622615662912.correct : A095698.P3561111622615662912.Spec := by
  intro n
  rw [show A095698 (n + 1) = (A095698.P10922258953679555537.a n : ℤ) by simp [A095698]]
  exact closed n

