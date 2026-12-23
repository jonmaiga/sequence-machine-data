import Prog.A092.A0920
import Proof.A011.A011371
import Proof.Lib.Valuation
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

open SequenceMachineLib


/-! `1 OR j` sets the least bit, so `1 + (1 OR j) = 2 * (⌊j/2⌋ + 1)`. The sum of those
2-adic valuations from `j = 0` to `n` therefore gains `v₂(n+2) + v₂(n+3)` at each step, which is
exactly how `v₂((n+1)!) + v₂((n+2)!)` grows. `A011371` is that factorial valuation. -/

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

private theorem one_add_lor (j : ℕ) : 1 + Nat.lor 1 j = 2 * (j / 2 + 1) := by
  rw [lor_one_shift]
  ring

private theorem term_val (j : ℕ) :
    valuation (1 + Nat.lor 1 j) 2 = 1 + padicValNat 2 (j / 2 + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [one_add_lor, SequenceProof.valuation_eq_factorization _ _ Nat.prime_two (by omega),
    Nat.factorization_def _ Nat.prime_two, padicValNat.mul (by decide) (by omega), padicValNat_self]

private theorem step_padic (n : ℕ) :
    1 + padicValNat 2 ((n + 1) / 2 + 1) =
      padicValNat 2 (n + 2) + padicValNat 2 (n + 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.even_or_odd' (n + 1) with ⟨t, ht | ht⟩
  · have hdiv : (n + 1) / 2 + 1 = t + 1 := by omega
    have h2 : n + 2 = 2 * t + 1 := by omega
    have h3 : n + 3 = 2 * t + 2 := by omega
    have hodd : padicValNat 2 (2 * t + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have heven : padicValNat 2 (2 * t + 2) = padicValNat 2 (t + 1) + 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, padicValNat.mul (by decide) (by omega),
        padicValNat_self]
      ring
    rw [hdiv, h2, h3, hodd, heven]
    ring
  · have hdiv : (n + 1) / 2 + 1 = t + 1 := by omega
    have h2 : n + 2 = 2 * t + 2 := by omega
    have h3 : n + 3 = 2 * t + 3 := by omega
    have heven : padicValNat 2 (2 * t + 2) = padicValNat 2 (t + 1) + 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, padicValNat.mul (by decide) (by omega),
        padicValNat_self]
      ring
    have hodd : padicValNat 2 (2 * t + 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    rw [hdiv, h2, h3, heven, hodd]
    ring

private theorem sum_closed (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), valuation (1 + Nat.lor 1 j) 2) =
      padicValNat 2 (n + 1).factorial + padicValNat 2 (n + 2).factorial := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, term_val]
    have h1 : padicValNat 2 (0 / 2 + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : padicValNat 2 (Nat.factorial 2) = 1 := by
      rw [show Nat.factorial 2 = 2 by rfl, padicValNat_self]
    have h0 : padicValNat 2 (Nat.factorial 1) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    rw [h1, h2, h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, term_val, step_padic n]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1),
      padicValNat.mul (by omega) (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)),
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

theorem A092054.P8090571324359894805.correct : A092054.P8090571324359894805.Spec := by
  intro n
  simp only [A092054.P8090571324359894805.a, memo_apply]
  rw [show A092054 (n + 1) = (A092054.P3004155382527518581.a n : ℤ) by simp [A092054]]
  simp only [A092054.P3004155382527518581.a, A092054.P3004155382527518581.f1, memo_apply]
  rw [sum_closed, Nat.cast_add, ← A011371.anchor (n + 1), ← A011371.anchor (n + 2)]

