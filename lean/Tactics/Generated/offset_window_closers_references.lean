-- Written by `sequencedb-tools lean` from Tactics/offset_window_closers_references.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `offset_window_closers_references` for a claim. -/
def Tactics.offset_window_closers_references (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"first
| (fail_if_success (intro n; simp only [{sequence}, Nat.add_sub_cancel, {definitions}, {references}, SequenceMachineLib.memo_apply]; first | unfold Int.floor | unfold Int.ceil | unfold SequenceMachineLib.roundAway | unfold Nat.factorization | unfold Nat.divisors | unfold Int.tmod | unfold SequenceMachineLib.triRow | unfold SequenceMachineLib.triCol | unfold Int.gcd | unfold Nat.gcd | unfold Int.land | unfold Int.xor | unfold SequenceMachineLib.valuation)
   intro n
   have hsq : ∀ k : ℕ, ((((k + 1) ^ 2 : ℕ) : ℤ) - ((k ^ 2 : ℕ) : ℤ)).toNat = 2 * k + 1 := by
     intro k; push_cast; ring_nf; omega
   have hra : ∀ z : ℤ, SequenceMachineLib.roundAway (z : ℚ) = z := by
     intro z; simp only [SequenceMachineLib.roundAway, Int.floor_intCast_add, ← Int.cast_neg]; norm_num
   induction n using Nat.strong_induction_on with
   | _ n ih =>
     match n with
     | m + 5 =>
       have h1 := ih (m + 4) (by omega)
       have h2 := ih (m + 3) (by omega)
       have h3 := ih (m + 2) (by omega)
       have h4 := ih (m + 1) (by omega)
       simp only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, hsq] at h1 h2 h3 h4 ⊢
       simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_eq_lags, Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.sub_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, zero_add, add_zero, zero_mul, mul_one, Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.add_lt_add_iff_left, Nat.reduceLT, Nat.lt_add_right_iff_pos, Nat.ofNat_pos, ↓reduceIte, Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_add, Nat.add_assoc, Nat.add_mod m, Nat.mod_mod, Nat.reduceMod, Nat.zero_mod] at h1 h2 h3 h4 ⊢
       all_goals push_cast at h1 h2 h3 h4 ⊢
       all_goals first | linarith | omega | (ring_nf at h1 h2 h3 h4 ⊢; linarith) | (norm_cast at h1 h2 h3 h4 ⊢; try simp only [Int.ceil_natCast, Int.ceil_intCast, Int.floor_natCast, Int.floor_intCast, hra] at h1 h2 h3 h4 ⊢; push_cast at h1 h2 h3 h4 ⊢; ring_nf at h1 h2 h3 h4 ⊢; linarith)
     | 0 | 1 | 2 | 3 | 4 =>
       simp (disch := decide) only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, Finset.sum_range_succ, Finset.sum_range_zero, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reducePow, List.getElem_cons_succ, List.getElem_cons_zero, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceAbs, Int.reducePow, Int.reduceToNat, Int.reduceTMod, Int.reduceTDiv, Int.reduceDiv, Int.reduceMod, Int.reduceFDiv, Nat.cast_ofNat, ↓reduceIte, Nat.reduceLT]
       try norm_num [SequenceMachineLib.roundAway, Nat.choose_eq_zero_of_lt, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, Finset.sum_range_succ]
       try decide)
| (intro n
   simp only [{sequence}, Nat.add_sub_cancel, Nat.add_sub_cancel_left, {definitions}, {references}, SequenceMachineLib.memo_apply]
   try push_cast
   try simp only [Int.floor_intCast, Int.floor_natCast, Int.floor_div_natCast, Int.cast_id, Int.toNat_natCast]
   try push_cast
   first
     | with_implicit rfl
     | ring1
     | omega
     | (zify; ring1)
     | (congr 1 <;> omega)
     | (ring_nf; omega)
     | (simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℚ)]; done)
     | (simp; done)
     | (field_simp; ring1)
     | (simp; ring_nf; simp; done)
     | (norm_num [Finset.sum_range_succ, Finset.sum_range_zero] <;> push_cast <;> ring1)
     | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring1)
     | (field_simp; ring_nf; done))"# c

register_sequence_tactic Tactics.offset_window_closers_references
