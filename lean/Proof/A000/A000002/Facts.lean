import Prog.A000.A0000

open SequenceMachineLib

/-! Facts about A000002 (Kolakoski) from its definition `(3+(-1)^A156253(n+1))/2`. -/

private theorem roundAway_natCast (k : ℕ) : roundAway (k : ℚ) = k := by
  have h : (0 : ℚ) ≤ k := by positivity
  simp only [roundAway, h, ↓reduceIte]
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

private theorem gcd_two (x : ℕ) : ((3 + (-1 : ℚ) ^ ((x : ℤ))) / 2) = (Nat.gcd x 2 : ℚ) := by
  rw [zpow_natCast, Nat.gcd_comm, Nat.gcd_rec]
  rcases Nat.even_or_odd x with h | h
  · rw [h.neg_one_pow, Nat.even_iff.mp h]
    norm_num
  · rw [h.neg_one_pow, Nat.odd_iff.mp h]
    norm_num

/-- A term is 1 where A156253 is odd and 2 where it is even. -/
theorem A000002.eq_gcd (i : ℕ) : A000002 (i + 1) = Int.gcd (A156253 (i + 1)) 2 := by
  simp only [A000002, A000002.P13330532946811820297.a, memo_apply, A156253, Nat.add_sub_cancel]
  rw [gcd_two, roundAway_natCast]
  rfl

/-- The partial sums of A000002, with A156253. -/
theorem A000002.sum_eq (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, A000002 i = ((∑ i ∈ Finset.range k, Int.gcd (A156253 (i + 1)) 2 : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, A000002.eq_gcd, Finset.sum_range_succ]
    push_cast
    ring
