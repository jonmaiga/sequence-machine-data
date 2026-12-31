-- n = 249002
import Prog.A078.A0783
import Mathlib.Tactic

open SequenceMachineLib

/-- A nonzero value of `Nat.nth p` satisfies `p`. -/
private theorem nth_mem_of_ne_zero {p : ℕ → Prop} {n : ℕ} (h : Nat.nth p n ≠ 0) : p (Nat.nth p n) := by
  by_cases hf : (Set.ofPred p).Finite
  · rcases Nat.lt_or_ge n hf.toFinset.card with hn | hn
    · exact Nat.nth_mem_of_lt_card hf hn
    · exact absurd (Nat.nth_of_card_le hf hn) h
  · exact Nat.nth_mem_of_infinite hf n

private theorem a078358_f1 (k : ℕ) (hk : k ≤ 499) : A078358.P12184253093741277775.f1 k = k * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : A078358.P12184253093741277775.f1 (k + 1)
        = A078358.P12184253093741277775.f1 k + 2 * ((k + 1) % 500) := by
      simp only [A078358.P12184253093741277775.f1, A078358.P12184253093741277775.f2, memo]
      exact Finset.sum_range_succ _ _
    rw [e, ih (by omega), Nat.mod_eq_of_lt (by omega)]; ring

/-- The program lists the numbers that are no sum of `2*j % 500`. These sums are the k*(k+1) up to 499*500 = 249500. The
next two terms are 0 and 2, so 249502 is a sum too and not in the list, but it is the term of the sequence at 249002. -/
theorem A078358.P12184253093741277775.incorrect : ¬ A078358.P12184253093741277775.Spec := by
  intro h
  have := h 249002
  have r : A078358 (249002 + 1) = 249502 := by
    have e : ⌈Real.sqrt (((249002 : ℕ) : ℝ) + 1)⌉ = 500 := by
      rw [Int.ceil_eq_iff]
      constructor
      · refine Real.lt_sqrt_of_sq_lt ?_; norm_num
      · refine Real.sqrt_le_iff.mpr ?_; norm_num
    simp only [A078358, A078358.P11401124287563201188.a, memo, Nat.add_sub_cancel, e]; norm_num
  rw [r] at this
  have t : A078358.P12184253093741277775.a 249002 = 249502 := by exact_mod_cast this
  simp only [A078358.P12184253093741277775.a, memo, nth_eq] at t
  have hp := nth_mem_of_ne_zero (n := 249002)
    (p := fun x => ∀ j, A078358.P12184253093741277775.f1 j ≠ x) (by rw [t]; norm_num)
  rw [t] at hp
  refine hp 501 ?_
  have e : ∀ k, A078358.P12184253093741277775.f1 (k + 1)
      = A078358.P12184253093741277775.f1 k + 2 * ((k + 1) % 500) := by
    intro k
    simp only [A078358.P12184253093741277775.f1, A078358.P12184253093741277775.f2, memo]
    exact Finset.sum_range_succ _ _
  rw [show 501 = 499 + 1 + 1 by norm_num, e, e, a078358_f1 499 (by norm_num)]
