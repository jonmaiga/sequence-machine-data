import Prog.A181.A1815
import Mathlib.Tactic

/-!
Proof of `A181555.P3293941976516487284.correct`:
`A121281 (∑ j ∈ Finset.range (n + 1), j) ^ n = A002110 n ^ n`.
-/

namespace A181555.P3293941976516487284

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private lemma sum_range_succ_eq_tri (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), j = n * (n + 1) / 2 := by
  rw [Finset.sum_range_id]
  simp [Nat.mul_comm]

private lemma triRow_tri (n : ℕ) : SequenceMachineLib.triRow (n * (n + 1) / 2) = n := by
  unfold SequenceMachineLib.triRow
  have hsq : 8 * (n * (n + 1) / 2) + 1 = (2 * n + 1) * (2 * n + 1) := by
    have h2 := two_mul_tri n
    nlinarith
  rw [hsq, Nat.sqrt_eq]
  omega

private lemma triCol_tri (n : ℕ) : SequenceMachineLib.triCol (n * (n + 1) / 2) = 0 := by
  unfold SequenceMachineLib.triCol
  rw [triRow_tri]
  omega

private lemma roundAway_intCast_rat (k : ℤ) : SequenceMachineLib.roundAway (k : ℚ) = k := by
  unfold SequenceMachineLib.roundAway
  split_ifs with h
  · rw [Int.floor_eq_iff]
    constructor <;> norm_num
  · have hneg : -⌊-(k : ℚ) + 1 / 2⌋ = k ↔ ⌊-(k : ℚ) + 1 / 2⌋ = -k := by omega
    rw [hneg, Int.floor_eq_iff]
    constructor <;> push_cast <;> norm_num

private lemma A000040_f1_pos : ∀ j : ℕ, 0 < A000040.P3917089138138407011.f1 j
  | 0 => by
    unfold A000040.P3917089138138407011.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  | 1 => by
    unfold A000040.P3917089138138407011.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  | j + 2 => by
    have ih := A000040_f1_pos (j + 1)
    unfold A000040.P3917089138138407011.f1 at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    omega

private lemma A000040_ne_zero (n : ℕ) : A000040 n ≠ 0 := by
  unfold A000040 A000040.P3917089138138407011.a
  simp only [SequenceMachineLib.memo_apply]
  exact_mod_cast (A000040_f1_pos _).ne'

private lemma A002110_succ (n : ℕ) : A002110 (n + 1) = A000040 (n + 1) * A002110 n := by
  unfold A002110 A002110.P13704446489392701398.a
  rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
  simp

private lemma A014132_tri_succ (n : ℕ) :
    A014132 (n * (n + 1) / 2 + 1) = ((n * (n + 1) / 2 : ℕ) : ℤ) + n + 2 := by
  set T : ℕ := n * (n + 1) / 2 with hT
  have h2T : 2 * T = n * (n + 1) := two_mul_tri n
  have h2TR : (2 : ℝ) * (T : ℝ) = (n : ℝ) * (n + 1) := by exact_mod_cast h2T
  unfold A014132 A014132.P14290115325126423420.a
  simp only [Nat.add_sub_cancel, SequenceMachineLib.memo_apply]
  have hround :
      SequenceMachineLib.roundAway (Real.sqrt (2 * ((T : ℝ) + 1))) = (n : ℤ) + 1 := by
    unfold SequenceMachineLib.roundAway
    rw [ite_eq_left (Real.sqrt_nonneg _), Int.floor_eq_iff]
    have hnn : (0 : ℝ) ≤ 2 * ((T : ℝ) + 1) := by positivity
    have hsq : Real.sqrt (2 * ((T : ℝ) + 1)) ^ 2 = 2 * ((T : ℝ) + 1) := Real.sq_sqrt hnn
    have hs : 0 ≤ Real.sqrt (2 * ((T : ℝ) + 1)) := Real.sqrt_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    constructor <;> nlinarith
  rw [hround]
  omega

private lemma tmod_tri (n : ℕ) :
    Int.tmod ((((n * (n + 1) / 2 : ℕ) : ℤ) + 1) ^ 2 + 2) (((n * (n + 1) / 2 : ℕ) : ℤ) + n + 2) =
      ((n * (n + 1) / 2 : ℕ) : ℤ) + 1 := by
  set T : ℕ := n * (n + 1) / 2
  have h2T : 2 * T = n * (n + 1) := two_mul_tri n
  have h2TZ : (2 : ℤ) * (T : ℤ) = (n : ℤ) * (n + 1) := by exact_mod_cast h2T
  have ha : (0 : ℤ) ≤ ((T : ℤ) + 1) ^ 2 + 2 := by positivity
  rw [Int.tmod_eq_emod_of_nonneg ha]
  rw [show (((T : ℤ) + 1) ^ 2 + 2) = ((T : ℤ) + n + 2) * ((T : ℤ) - n + 1) + ((T : ℤ) + 1) by
    nlinarith]
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private lemma A077011_tri_succ (n : ℕ) :
    A077011 (n * (n + 1) / 2 + 1) = A002110 n := by
  unfold A077011 A077011.P6860682218887191644.a
  simp only [Nat.add_sub_cancel, SequenceMachineLib.memo_apply]
  rw [triRow_tri, triCol_tri]
  have hidx : n + 2 - (0 + 1) = n + 1 := by omega
  rw [hidx, A002110_succ]
  have hne : (A000040 (n + 1) : ℚ) ≠ 0 := by exact_mod_cast A000040_ne_zero (n + 1)
  push_cast
  rw [mul_div_cancel_left₀ _ hne]
  exact roundAway_intCast_rat (A002110 n)

private lemma A121281_tri (n : ℕ) : A121281 (n * (n + 1) / 2) = A002110 n := by
  unfold A121281 A121281.P9987452267455542035.a
  simp only [SequenceMachineLib.memo_apply]
  rw [A014132_tri_succ, tmod_tri]
  have htoNat : ((((n * (n + 1) / 2 : ℕ) : ℤ) + 1).toNat) = n * (n + 1) / 2 + 1 := by omega
  rw [htoNat, A077011_tri_succ]

end A181555.P3293941976516487284

theorem A181555.P3293941976516487284.correct : A181555.P3293941976516487284.Spec := by
  intro n
  unfold A181555.P3293941976516487284.a A181555.P3293941976516487284.f1 A181555 A181555.P5413728475479064369.a
  simp only [SequenceMachineLib.memo_apply]
  rw [A181555.P3293941976516487284.sum_range_succ_eq_tri,
      A181555.P3293941976516487284.A121281_tri]
