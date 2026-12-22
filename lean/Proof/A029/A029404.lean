import Prog.A029.A0294
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

set_option maxHeartbeats 14400000 in
/-- A029404: Expansion of 1/((1-x^5)*(1-x^8)*(1-x^9)*(1-x^11)). -/
theorem A029404.anchor (n : ℕ) :
    (A029404 n : ℚ) = coeff n (((1 - X ^ 5) * (1 - X ^ 8) * (1 - X ^ 9) * (1 - X ^ 11))⁻¹) := by
  have hr0 : ∀ n, A025892 n = SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A025892 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A025892 1 = 0 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 2 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A025892 2 = 0 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 3 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A025892 3 = 0 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 4 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A025892 4 = 0 := by rw [hr0]; exact o0_4
  have o0_5 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 5 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_5 : A025892 5 = 1 := by rw [hr0]; exact o0_5
  have o0_6 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 6 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_6 : A025892 6 = 0 := by rw [hr0]; exact o0_6
  have o0_7 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 7 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_7 : A025892 7 = 0 := by rw [hr0]; exact o0_7
  have o0_8 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 8 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_8 : A025892 8 = 0 := by rw [hr0]; exact o0_8
  have o0_9 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 9 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_9 : A025892 9 = 1 := by rw [hr0]; exact o0_9
  have o0_10 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 10 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_10 : A025892 10 = 1 := by rw [hr0]; exact o0_10
  have o0_11 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 11 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_11 : A025892 11 = 1 := by rw [hr0]; exact o0_11
  have o0_12 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 12 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_12 : A025892 12 = 0 := by rw [hr0]; exact o0_12
  have o0_13 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 13 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_13 : A025892 13 = 0 := by rw [hr0]; exact o0_13
  have o0_14 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 14 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_14 : A025892 14 = 1 := by rw [hr0]; exact o0_14
  have o0_15 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 15 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_15 : A025892 15 = 1 := by rw [hr0]; exact o0_15
  have o0_16 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 16 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_16 : A025892 16 = 1 := by rw [hr0]; exact o0_16
  have o0_17 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 17 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_17 : A025892 17 = 0 := by rw [hr0]; exact o0_17
  have o0_18 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 18 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_18 : A025892 18 = 1 := by rw [hr0]; exact o0_18
  have o0_19 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 19 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_19 : A025892 19 = 1 := by rw [hr0]; exact o0_19
  have o0_20 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 20 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_20 : A025892 20 = 2 := by rw [hr0]; exact o0_20
  have o0_21 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 21 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_21 : A025892 21 = 1 := by rw [hr0]; exact o0_21
  have o0_22 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 22 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_22 : A025892 22 = 1 := by rw [hr0]; exact o0_22
  have o0_23 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 23 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_23 : A025892 23 = 1 := by rw [hr0]; exact o0_23
  have o0_24 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 24 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_24 : A025892 24 = 1 := by rw [hr0]; exact o0_24
  have o0_25 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 25 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_25 : A025892 25 = 2 := by rw [hr0]; exact o0_25
  have o0_26 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 26 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_26 : A025892 26 = 1 := by rw [hr0]; exact o0_26
  have o0_27 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 27 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_27 : A025892 27 = 2 := by rw [hr0]; exact o0_27
  have o0_28 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 28 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_28 : A025892 28 = 1 := by rw [hr0]; exact o0_28
  have o0_29 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 29 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_29 : A025892 29 = 2 := by rw [hr0]; exact o0_29
  have o0_30 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 30 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_30 : A025892 30 = 2 := by rw [hr0]; exact o0_30
  have o0_31 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 31 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_31 : A025892 31 = 2 := by rw [hr0]; exact o0_31
  have o0_32 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 32 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_32 : A025892 32 = 2 := by rw [hr0]; exact o0_32
  have hr1 : ∀ n, A029098 n = SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] n := fun _ => rfl
  have o1_0 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_0 : A029098 0 = 1 := by rw [hr1]; exact o1_0
  have o1_1 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_1 : A029098 1 = 1 := by rw [hr1]; exact o1_1
  have o1_2 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 2 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_2 : A029098 2 = 1 := by rw [hr1]; exact o1_2
  have o1_3 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_3 : A029098 3 = 1 := by rw [hr1]; exact o1_3
  have o1_4 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 4 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_4 : A029098 4 = 1 := by rw [hr1]; exact o1_4
  have o1_5 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 5 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_5 : A029098 5 = 2 := by rw [hr1]; exact o1_5
  have o1_6 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 6 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_6 : A029098 6 = 2 := by rw [hr1]; exact o1_6
  have o1_7 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 7 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_7 : A029098 7 = 2 := by rw [hr1]; exact o1_7
  have o1_8 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 8 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_8 : A029098 8 = 3 := by rw [hr1]; exact o1_8
  have o1_9 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 9 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_9 : A029098 9 = 3 := by rw [hr1]; exact o1_9
  have o1_10 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 10 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_10 : A029098 10 = 4 := by rw [hr1]; exact o1_10
  have o1_11 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 11 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_11 : A029098 11 = 5 := by rw [hr1]; exact o1_11
  have o1_12 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 12 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_12 : A029098 12 = 5 := by rw [hr1]; exact o1_12
  have o1_13 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 13 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_13 : A029098 13 = 6 := by rw [hr1]; exact o1_13
  have o1_14 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 14 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_14 : A029098 14 = 6 := by rw [hr1]; exact o1_14
  have o1_15 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 15 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_15 : A029098 15 = 7 := by rw [hr1]; exact o1_15
  have o1_16 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 16 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_16 : A029098 16 = 9 := by rw [hr1]; exact o1_16
  have o1_17 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 17 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_17 : A029098 17 = 9 := by rw [hr1]; exact o1_17
  have o1_18 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 18 = 10 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_18 : A029098 18 = 10 := by rw [hr1]; exact o1_18
  have o1_19 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 19 = 11 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_19 : A029098 19 = 11 := by rw [hr1]; exact o1_19
  have o1_20 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 20 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_20 : A029098 20 = 12 := by rw [hr1]; exact o1_20
  have o1_21 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 21 = 14 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_21 : A029098 21 = 14 := by rw [hr1]; exact o1_21
  have o1_22 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 22 = 15 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_22 : A029098 22 = 15 := by rw [hr1]; exact o1_22
  have o1_23 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 23 = 16 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_23 : A029098 23 = 16 := by rw [hr1]; exact o1_23
  have o1_24 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 24 = 18 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_24 : A029098 24 = 18 := by rw [hr1]; exact o1_24
  have o1_25 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 25 = 19 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_25 : A029098 25 = 19 := by rw [hr1]; exact o1_25
  have o1_26 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 26 = 21 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_26 : A029098 26 = 21 := by rw [hr1]; exact o1_26
  have o1_27 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 27 = 23 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_27 : A029098 27 = 23 := by rw [hr1]; exact o1_27
  have o1_28 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 28 = 24 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_28 : A029098 28 = 24 := by rw [hr1]; exact o1_28
  have o1_29 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 29 = 26 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_29 : A029098 29 = 26 := by rw [hr1]; exact o1_29
  have o1_30 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 30 = 28 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_30 : A029098 30 = 28 := by rw [hr1]; exact o1_30
  have o1_31 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 31 = 30 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_31 : A029098 31 = 30 := by rw [hr1]; exact o1_31
  have o1_32 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] 32 = 33 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_32 : A029098 32 = 33 := by rw [hr1]; exact o1_32
  have hr2 : ∀ n, A029101 n = SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] n := fun _ => rfl
  have o2_0 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_0 : A029101 0 = 1 := by rw [hr2]; exact o2_0
  have o2_1 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_1 : A029101 1 = 1 := by rw [hr2]; exact o2_1
  have o2_2 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 2 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_2 : A029101 2 = 1 := by rw [hr2]; exact o2_2
  have o2_3 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_3 : A029101 3 = 1 := by rw [hr2]; exact o2_3
  have o2_4 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 4 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_4 : A029101 4 = 1 := by rw [hr2]; exact o2_4
  have o2_5 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 5 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_5 : A029101 5 = 2 := by rw [hr2]; exact o2_5
  have o2_6 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 6 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_6 : A029101 6 = 2 := by rw [hr2]; exact o2_6
  have o2_7 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 7 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_7 : A029101 7 = 2 := by rw [hr2]; exact o2_7
  have o2_8 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 8 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_8 : A029101 8 = 2 := by rw [hr2]; exact o2_8
  have o2_9 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 9 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_9 : A029101 9 = 3 := by rw [hr2]; exact o2_9
  have o2_10 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 10 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_10 : A029101 10 = 4 := by rw [hr2]; exact o2_10
  have o2_11 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 11 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_11 : A029101 11 = 5 := by rw [hr2]; exact o2_11
  have o2_12 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 12 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_12 : A029101 12 = 5 := by rw [hr2]; exact o2_12
  have o2_13 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 13 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_13 : A029101 13 = 5 := by rw [hr2]; exact o2_13
  have o2_14 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 14 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_14 : A029101 14 = 6 := by rw [hr2]; exact o2_14
  have o2_15 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 15 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_15 : A029101 15 = 7 := by rw [hr2]; exact o2_15
  have o2_16 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 16 = 8 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_16 : A029101 16 = 8 := by rw [hr2]; exact o2_16
  have o2_17 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 17 = 8 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_17 : A029101 17 = 8 := by rw [hr2]; exact o2_17
  have o2_18 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 18 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_18 : A029101 18 = 9 := by rw [hr2]; exact o2_18
  have o2_19 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 19 = 10 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_19 : A029101 19 = 10 := by rw [hr2]; exact o2_19
  have o2_20 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 20 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_20 : A029101 20 = 12 := by rw [hr2]; exact o2_20
  have o2_21 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 21 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_21 : A029101 21 = 13 := by rw [hr2]; exact o2_21
  have o2_22 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 22 = 14 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_22 : A029101 22 = 14 := by rw [hr2]; exact o2_22
  have o2_23 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 23 = 15 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_23 : A029101 23 = 15 := by rw [hr2]; exact o2_23
  have o2_24 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 24 = 16 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_24 : A029101 24 = 16 := by rw [hr2]; exact o2_24
  have o2_25 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 25 = 18 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_25 : A029101 25 = 18 := by rw [hr2]; exact o2_25
  have o2_26 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 26 = 19 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_26 : A029101 26 = 19 := by rw [hr2]; exact o2_26
  have o2_27 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 27 = 21 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_27 : A029101 27 = 21 := by rw [hr2]; exact o2_27
  have o2_28 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 28 = 22 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_28 : A029101 28 = 22 := by rw [hr2]; exact o2_28
  have o2_29 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 29 = 24 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_29 : A029101 29 = 24 := by rw [hr2]; exact o2_29
  have o2_30 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 30 = 26 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_30 : A029101 30 = 26 := by rw [hr2]; exact o2_30
  have o2_31 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 31 = 28 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_31 : A029101 31 = 28 := by rw [hr2]; exact o2_31
  have o2_32 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] 32 = 30 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_32 : A029101 32 = 30 := by rw [hr2]; exact o2_32
  have step : ∀ k, A029404.P15874426153803631495.a k =
      A025892 k + (A029098 k - A029101 k) := by
    intro k
    unfold A029404.P15874426153803631495.a 
    simp only [SequenceMachineLib.memo_apply]
    try ring
  have v0 : A029404.P15874426153803631495.a 0 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v1 : A029404.P15874426153803631495.a 1 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v2 : A029404.P15874426153803631495.a 2 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v3 : A029404.P15874426153803631495.a 3 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v4 : A029404.P15874426153803631495.a 4 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v5 : A029404.P15874426153803631495.a 5 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v6 : A029404.P15874426153803631495.a 6 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v7 : A029404.P15874426153803631495.a 7 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v8 : A029404.P15874426153803631495.a 8 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v9 : A029404.P15874426153803631495.a 9 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v10 : A029404.P15874426153803631495.a 10 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v11 : A029404.P15874426153803631495.a 11 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v12 : A029404.P15874426153803631495.a 12 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v13 : A029404.P15874426153803631495.a 13 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v14 : A029404.P15874426153803631495.a 14 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v15 : A029404.P15874426153803631495.a 15 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v16 : A029404.P15874426153803631495.a 16 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v17 : A029404.P15874426153803631495.a 17 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v18 : A029404.P15874426153803631495.a 18 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v19 : A029404.P15874426153803631495.a 19 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v20 : A029404.P15874426153803631495.a 20 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v21 : A029404.P15874426153803631495.a 21 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v22 : A029404.P15874426153803631495.a 22 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v23 : A029404.P15874426153803631495.a 23 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v24 : A029404.P15874426153803631495.a 24 = 3 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v25 : A029404.P15874426153803631495.a 25 = 3 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v26 : A029404.P15874426153803631495.a 26 = 3 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v27 : A029404.P15874426153803631495.a 27 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v28 : A029404.P15874426153803631495.a 28 = 3 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v29 : A029404.P15874426153803631495.a 29 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v30 : A029404.P15874426153803631495.a 30 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v31 : A029404.P15874426153803631495.a 31 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have v32 : A029404.P15874426153803631495.a 32 = 5 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r0_29, r0_30, r0_31, r0_32, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r1_29, r1_30, r1_31, r1_32, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28, r2_29, r2_30, r2_31, r2_32]
  have o0 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 2 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 3 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 4 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 5 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 6 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o7 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 7 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o8 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 8 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o9 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 9 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o10 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 10 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o11 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 11 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o12 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 12 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o13 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 13 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o14 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 14 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o15 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 15 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o16 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 16 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o17 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 17 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o18 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 18 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o19 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 19 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o20 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 20 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o21 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 21 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o22 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 22 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o23 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 23 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o24 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 24 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o25 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 25 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o26 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 26 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o27 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 27 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o28 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 28 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o29 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 29 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o30 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 30 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o31 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 31 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o32 : SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] 32 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A029404.P15874426153803631495.a n = SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1]) [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, -1, -1, 0, -1, -1, 0, -1, -1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1] 33 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 33)
      have h1 := step (m + 32)
      have h2 := step (m + 31)
      have h3 := step (m + 30)
      have h4 := step (m + 29)
      have h5 := step (m + 28)
      have h6 := step (m + 27)
      have h7 := step (m + 26)
      have h8 := step (m + 25)
      have h9 := step (m + 24)
      have h10 := step (m + 23)
      have h11 := step (m + 22)
      have h12 := step (m + 21)
      have h13 := step (m + 20)
      have h14 := step (m + 19)
      have h15 := step (m + 18)
      have h16 := step (m + 17)
      have h17 := step (m + 16)
      have h18 := step (m + 15)
      have h19 := step (m + 14)
      have h20 := step (m + 13)
      have h21 := step (m + 12)
      have h22 := step (m + 11)
      have h23 := step (m + 10)
      have h24 := step (m + 9)
      have h25 := step (m + 8)
      have h26 := step (m + 7)
      have h27 := step (m + 6)
      have h28 := step (m + 5)
      have h29 := step (m + 4)
      have h30 := step (m + 3)
      have h31 := step (m + 2)
      have h32 := step (m + 1)
      have h33 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
      simp only [hr0, hr1, hr2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
      have q0_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1] [1, 0, 0, 0, 0, 0, 0, 0, -1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] rfl rfl rfl (m + 33) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 33 - 1 = m + 32 by omega, show m + 33 - 2 = m + 31 by omega, show m + 33 - 3 = m + 30 by omega, show m + 33 - 4 = m + 29 by omega, show m + 33 - 5 = m + 28 by omega, show m + 33 - 6 = m + 27 by omega, show m + 33 - 7 = m + 26 by omega, show m + 33 - 8 = m + 25 by omega, show m + 33 - 9 = m + 24 by omega, show m + 33 - 10 = m + 23 by omega, show m + 33 - 11 = m + 22 by omega, show m + 33 - 12 = m + 21 by omega, show m + 33 - 13 = m + 20 by omega, show m + 33 - 14 = m + 19 by omega, show m + 33 - 15 = m + 18 by omega, show m + 33 - 16 = m + 17 by omega, show m + 33 - 17 = m + 16 by omega, show m + 33 - 18 = m + 15 by omega, show m + 33 - 19 = m + 14 by omega, show m + 33 - 20 = m + 13 by omega, show m + 33 - 21 = m + 12 by omega, show m + 33 - 22 = m + 11 by omega, show m + 33 - 23 = m + 10 by omega, show m + 33 - 24 = m + 9 by omega, show m + 33 - 25 = m + 8 by omega, show m + 33 - 26 = m + 7 by omega, show m + 33 - 27 = m + 6 by omega, show m + 33 - 28 = m + 5 by omega, show m + 33 - 29 = m + 4 by omega, show m + 33 - 30 = m + 3 by omega, show m + 33 - 31 = m + 2 by omega, show m + 33 - 32 = m + 1 by omega, show m + 33 - 33 = m by omega] at q0_0
      have q1_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1] [1, 1, 1, 1, 1, 1, 1, 1, 1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] rfl rfl rfl (m + 33) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 33 - 1 = m + 32 by omega, show m + 33 - 2 = m + 31 by omega, show m + 33 - 3 = m + 30 by omega, show m + 33 - 4 = m + 29 by omega, show m + 33 - 5 = m + 28 by omega, show m + 33 - 6 = m + 27 by omega, show m + 33 - 7 = m + 26 by omega, show m + 33 - 8 = m + 25 by omega, show m + 33 - 9 = m + 24 by omega, show m + 33 - 10 = m + 23 by omega, show m + 33 - 11 = m + 22 by omega, show m + 33 - 12 = m + 21 by omega, show m + 33 - 13 = m + 20 by omega, show m + 33 - 14 = m + 19 by omega, show m + 33 - 15 = m + 18 by omega, show m + 33 - 16 = m + 17 by omega, show m + 33 - 17 = m + 16 by omega, show m + 33 - 18 = m + 15 by omega, show m + 33 - 19 = m + 14 by omega, show m + 33 - 20 = m + 13 by omega, show m + 33 - 21 = m + 12 by omega, show m + 33 - 22 = m + 11 by omega, show m + 33 - 23 = m + 10 by omega, show m + 33 - 24 = m + 9 by omega, show m + 33 - 25 = m + 8 by omega, show m + 33 - 26 = m + 7 by omega, show m + 33 - 27 = m + 6 by omega, show m + 33 - 28 = m + 5 by omega, show m + 33 - 29 = m + 4 by omega, show m + 33 - 30 = m + 3 by omega, show m + 33 - 31 = m + 2 by omega, show m + 33 - 32 = m + 1 by omega, show m + 33 - 33 = m by omega] at q1_0
      have q2_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 1] [1, 1, 1, 1, 1, 1, 1, 1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] rfl rfl rfl (m + 33) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 33 - 1 = m + 32 by omega, show m + 33 - 2 = m + 31 by omega, show m + 33 - 3 = m + 30 by omega, show m + 33 - 4 = m + 29 by omega, show m + 33 - 5 = m + 28 by omega, show m + 33 - 6 = m + 27 by omega, show m + 33 - 7 = m + 26 by omega, show m + 33 - 8 = m + 25 by omega, show m + 33 - 9 = m + 24 by omega, show m + 33 - 10 = m + 23 by omega, show m + 33 - 11 = m + 22 by omega, show m + 33 - 12 = m + 21 by omega, show m + 33 - 13 = m + 20 by omega, show m + 33 - 14 = m + 19 by omega, show m + 33 - 15 = m + 18 by omega, show m + 33 - 16 = m + 17 by omega, show m + 33 - 17 = m + 16 by omega, show m + 33 - 18 = m + 15 by omega, show m + 33 - 19 = m + 14 by omega, show m + 33 - 20 = m + 13 by omega, show m + 33 - 21 = m + 12 by omega, show m + 33 - 22 = m + 11 by omega, show m + 33 - 23 = m + 10 by omega, show m + 33 - 24 = m + 9 by omega, show m + 33 - 25 = m + 8 by omega, show m + 33 - 26 = m + 7 by omega, show m + 33 - 27 = m + 6 by omega, show m + 33 - 28 = m + 5 by omega, show m + 33 - 29 = m + 4 by omega, show m + 33 - 30 = m + 3 by omega, show m + 33 - 31 = m + 2 by omega, show m + 33 - 32 = m + 1 by omega, show m + 33 - 33 = m by omega] at q2_0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 33 - 1 = m + 32 by omega, show m + 33 - 2 = m + 31 by omega, show m + 33 - 3 = m + 30 by omega, show m + 33 - 4 = m + 29 by omega, show m + 33 - 5 = m + 28 by omega, show m + 33 - 6 = m + 27 by omega, show m + 33 - 7 = m + 26 by omega, show m + 33 - 8 = m + 25 by omega, show m + 33 - 9 = m + 24 by omega, show m + 33 - 10 = m + 23 by omega, show m + 33 - 11 = m + 22 by omega, show m + 33 - 12 = m + 21 by omega, show m + 33 - 13 = m + 20 by omega, show m + 33 - 14 = m + 19 by omega, show m + 33 - 15 = m + 18 by omega, show m + 33 - 16 = m + 17 by omega, show m + 33 - 17 = m + 16 by omega, show m + 33 - 18 = m + 15 by omega, show m + 33 - 19 = m + 14 by omega, show m + 33 - 20 = m + 13 by omega, show m + 33 - 21 = m + 12 by omega, show m + 33 - 22 = m + 11 by omega, show m + 33 - 23 = m + 10 by omega, show m + 33 - 24 = m + 9 by omega, show m + 33 - 25 = m + 8 by omega, show m + 33 - 26 = m + 7 by omega, show m + 33 - 27 = m + 6 by omega, show m + 33 - 28 = m + 5 by omega, show m + 33 - 29 = m + 4 by omega, show m + 33 - 30 = m + 3 by omega, show m + 33 - 31 = m + 2 by omega, show m + 33 - 32 = m + 1 by omega, show m + 33 - 33 = m by omega]
      linear_combination (1) * h0 + (-1) * h5 + (-1) * h8 + (-1) * h9 + (-1) * h11 + (1) * h13 + (1) * h14 + (1) * h16 + (1) * h17 + (1) * h19 + (1) * h20 + (-1) * h22 + (-1) * h24 + (-1) * h25 + (-1) * h28 + (1) * h33 + (1) * q0_0 + (1) * q1_0 + (-1) * q2_0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 33) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 33 - 1 = m + 32 by omega, show m + 33 - 2 = m + 31 by omega, show m + 33 - 3 = m + 30 by omega, show m + 33 - 4 = m + 29 by omega, show m + 33 - 5 = m + 28 by omega, show m + 33 - 6 = m + 27 by omega, show m + 33 - 7 = m + 26 by omega, show m + 33 - 8 = m + 25 by omega, show m + 33 - 9 = m + 24 by omega, show m + 33 - 10 = m + 23 by omega, show m + 33 - 11 = m + 22 by omega, show m + 33 - 12 = m + 21 by omega, show m + 33 - 13 = m + 20 by omega, show m + 33 - 14 = m + 19 by omega, show m + 33 - 15 = m + 18 by omega, show m + 33 - 16 = m + 17 by omega, show m + 33 - 17 = m + 16 by omega, show m + 33 - 18 = m + 15 by omega, show m + 33 - 19 = m + 14 by omega, show m + 33 - 20 = m + 13 by omega, show m + 33 - 21 = m + 12 by omega, show m + 33 - 22 = m + 11 by omega, show m + 33 - 23 = m + 10 by omega, show m + 33 - 24 = m + 9 by omega, show m + 33 - 25 = m + 8 by omega, show m + 33 - 26 = m + 7 by omega, show m + 33 - 27 = m + 6 by omega, show m + 33 - 28 = m + 5 by omega, show m + 33 - 29 = m + 4 by omega, show m + 33 - 30 = m + 3 by omega, show m + 33 - 31 = m + 2 by omega, show m + 33 - 32 = m + 1 by omega, show m + 33 - 33 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1] rfl (P := (1)) (Q := ((1 - X ^ 5) * (1 - X ^ 8) * (1 - X ^ 9) * (1 - X ^ 11)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A029404, hA]
