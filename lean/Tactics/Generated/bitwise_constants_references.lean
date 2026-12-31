-- Written by `sequencedb-tools lean` from Tactics/bitwise_constants_references.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `bitwise_constants_references` for a claim. -/
def Tactics.bitwise_constants_references (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"intro n
simp only [{sequence}, Nat.add_sub_cancel, Nat.add_sub_cancel_left, {definitions}, {references}, SequenceMachineLib.memo_apply]
fail_if_success fail_if_success (first | unfold Nat.land | unfold Nat.lor | unfold Nat.xor | unfold Int.land | unfold Int.lor | unfold Int.xor)
try push_cast
try simp (disch := decide) only [SequenceMachineLib.Bits.nat_lor_right_cast, SequenceMachineLib.Bits.nat_lor_left_cast, SequenceMachineLib.Bits.nat_xor_right_cast, SequenceMachineLib.Bits.nat_xor_left_cast]
try simp (disch := decide) only [SequenceMachineLib.Bits.nat_lor_right, SequenceMachineLib.Bits.nat_lor_left, SequenceMachineLib.Bits.nat_xor_right, SequenceMachineLib.Bits.nat_xor_left, SequenceMachineLib.Bits.nat_land_right, SequenceMachineLib.Bits.nat_land_left, SequenceMachineLib.Bits.nat_land_zero, SequenceMachineLib.Bits.nat_zero_land, SequenceMachineLib.Bits.nat_lor_zero, SequenceMachineLib.Bits.nat_zero_lor, SequenceMachineLib.Bits.nat_xor_zero, SequenceMachineLib.Bits.nat_zero_xor, SequenceMachineLib.Bits.int_lor_right, SequenceMachineLib.Bits.int_lor_left, SequenceMachineLib.Bits.int_xor_right, SequenceMachineLib.Bits.int_xor_left, SequenceMachineLib.Bits.int_land_right, SequenceMachineLib.Bits.int_land_left, SequenceMachineLib.Bits.int_land_right_neg, SequenceMachineLib.Bits.int_land_left_neg, SequenceMachineLib.Bits.int_land_zero, SequenceMachineLib.Bits.int_zero_land, SequenceMachineLib.Bits.int_land_neg_one, SequenceMachineLib.Bits.int_neg_one_land, SequenceMachineLib.Bits.int_lor_zero, SequenceMachineLib.Bits.int_zero_lor, SequenceMachineLib.Bits.int_lor_neg_one, SequenceMachineLib.Bits.int_neg_one_lor, SequenceMachineLib.Bits.int_xor_zero, SequenceMachineLib.Bits.int_zero_xor, SequenceMachineLib.Bits.int_xor_neg_one, SequenceMachineLib.Bits.int_neg_one_xor, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Int.reduceDiv, Int.reduceMod, Int.reduceNeg, Int.reduceMul, Int.reduceAdd, Int.reduceSub, mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add, Nat.sub_zero, sub_zero, ite_self]
try push_cast
fail_if_success (first | unfold Nat.land | unfold Nat.lor | unfold Nat.xor | unfold Int.land | unfold Int.lor | unfold Int.xor)
first
  | (simp only [SequenceMachineLib.Bits.nat_bit_ite, SequenceMachineLib.Bits.int_bit_ite, SequenceMachineLib.Bits.nat_bit_ite_cast]; push_cast; omega)
  | ((try split_ifs) <;> first | omega | ring1 | (push_cast; ring1) | (ring_nf; omega) | (norm_num; done) | (norm_num; ring1) | (norm_num; omega) | (norm_num; ring_nf; omega))
  | grind"# c

register_sequence_tactic Tactics.bitwise_constants_references
