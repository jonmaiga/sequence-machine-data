import Prog.A029.A0293
import Proof.Lib.RatGF
import Proof.Lib.LinRec

open PowerSeries

set_option maxHeartbeats 10000000 in
/-- A029300: Expansion of 1/((1-x^3)*(1-x^6)*(1-x^8)*(1-x^12)). -/
theorem A029300.anchor (n : ℕ) :
    (A029300 n : ℚ) = coeff n (((1 - X ^ 3) * (1 - X ^ 6) * (1 - X ^ 8) * (1 - X ^ 12))⁻¹) := by
  have hr0 : ∀ n, A025853 n = SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] n := fun _ => rfl
  have o0_0 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_0 : A025853 0 = 1 := by rw [hr0]; exact o0_0
  have o0_1 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_1 : A025853 1 = 0 := by rw [hr0]; exact o0_1
  have o0_2 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 2 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_2 : A025853 2 = 0 := by rw [hr0]; exact o0_2
  have o0_3 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_3 : A025853 3 = 1 := by rw [hr0]; exact o0_3
  have o0_4 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 4 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_4 : A025853 4 = 0 := by rw [hr0]; exact o0_4
  have o0_5 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 5 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_5 : A025853 5 = 0 := by rw [hr0]; exact o0_5
  have o0_6 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 6 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_6 : A025853 6 = 1 := by rw [hr0]; exact o0_6
  have o0_7 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 7 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_7 : A025853 7 = 0 := by rw [hr0]; exact o0_7
  have o0_8 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 8 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_8 : A025853 8 = 1 := by rw [hr0]; exact o0_8
  have o0_9 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 9 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_9 : A025853 9 = 1 := by rw [hr0]; exact o0_9
  have o0_10 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 10 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_10 : A025853 10 = 0 := by rw [hr0]; exact o0_10
  have o0_11 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 11 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_11 : A025853 11 = 1 := by rw [hr0]; exact o0_11
  have o0_12 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 12 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_12 : A025853 12 = 2 := by rw [hr0]; exact o0_12
  have o0_13 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 13 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_13 : A025853 13 = 0 := by rw [hr0]; exact o0_13
  have o0_14 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 14 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_14 : A025853 14 = 1 := by rw [hr0]; exact o0_14
  have o0_15 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 15 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_15 : A025853 15 = 2 := by rw [hr0]; exact o0_15
  have o0_16 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 16 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_16 : A025853 16 = 1 := by rw [hr0]; exact o0_16
  have o0_17 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 17 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_17 : A025853 17 = 1 := by rw [hr0]; exact o0_17
  have o0_18 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 18 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_18 : A025853 18 = 2 := by rw [hr0]; exact o0_18
  have o0_19 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 19 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_19 : A025853 19 = 1 := by rw [hr0]; exact o0_19
  have o0_20 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 20 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_20 : A025853 20 = 2 := by rw [hr0]; exact o0_20
  have o0_21 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 21 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_21 : A025853 21 = 2 := by rw [hr0]; exact o0_21
  have o0_22 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 22 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_22 : A025853 22 = 1 := by rw [hr0]; exact o0_22
  have o0_23 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 23 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_23 : A025853 23 = 2 := by rw [hr0]; exact o0_23
  have o0_24 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 24 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_24 : A025853 24 = 4 := by rw [hr0]; exact o0_24
  have o0_25 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 25 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_25 : A025853 25 = 1 := by rw [hr0]; exact o0_25
  have o0_26 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 26 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_26 : A025853 26 = 2 := by rw [hr0]; exact o0_26
  have o0_27 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 27 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_27 : A025853 27 = 4 := by rw [hr0]; exact o0_27
  have o0_28 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] 28 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r0_28 : A025853 28 = 2 := by rw [hr0]; exact o0_28
  have hr1 : ∀ n, A029155 n = SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] n := fun _ => rfl
  have o1_0 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_0 : A029155 0 = 1 := by rw [hr1]; exact o1_0
  have o1_1 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_1 : A029155 1 = 0 := by rw [hr1]; exact o1_1
  have o1_2 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 2 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_2 : A029155 2 = 1 := by rw [hr1]; exact o1_2
  have o1_3 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_3 : A029155 3 = 1 := by rw [hr1]; exact o1_3
  have o1_4 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 4 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_4 : A029155 4 = 1 := by rw [hr1]; exact o1_4
  have o1_5 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 5 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_5 : A029155 5 = 1 := by rw [hr1]; exact o1_5
  have o1_6 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 6 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_6 : A029155 6 = 3 := by rw [hr1]; exact o1_6
  have o1_7 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 7 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_7 : A029155 7 = 1 := by rw [hr1]; exact o1_7
  have o1_8 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 8 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_8 : A029155 8 = 3 := by rw [hr1]; exact o1_8
  have o1_9 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 9 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_9 : A029155 9 = 3 := by rw [hr1]; exact o1_9
  have o1_10 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 10 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_10 : A029155 10 = 3 := by rw [hr1]; exact o1_10
  have o1_11 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 11 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_11 : A029155 11 = 3 := by rw [hr1]; exact o1_11
  have o1_12 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 12 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_12 : A029155 12 = 7 := by rw [hr1]; exact o1_12
  have o1_13 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 13 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_13 : A029155 13 = 3 := by rw [hr1]; exact o1_13
  have o1_14 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 14 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_14 : A029155 14 = 7 := by rw [hr1]; exact o1_14
  have o1_15 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 15 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_15 : A029155 15 = 7 := by rw [hr1]; exact o1_15
  have o1_16 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 16 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_16 : A029155 16 = 7 := by rw [hr1]; exact o1_16
  have o1_17 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 17 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_17 : A029155 17 = 7 := by rw [hr1]; exact o1_17
  have o1_18 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 18 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_18 : A029155 18 = 13 := by rw [hr1]; exact o1_18
  have o1_19 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 19 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_19 : A029155 19 = 7 := by rw [hr1]; exact o1_19
  have o1_20 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 20 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_20 : A029155 20 = 13 := by rw [hr1]; exact o1_20
  have o1_21 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 21 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_21 : A029155 21 = 13 := by rw [hr1]; exact o1_21
  have o1_22 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 22 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_22 : A029155 22 = 13 := by rw [hr1]; exact o1_22
  have o1_23 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 23 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_23 : A029155 23 = 13 := by rw [hr1]; exact o1_23
  have o1_24 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 24 = 22 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_24 : A029155 24 = 22 := by rw [hr1]; exact o1_24
  have o1_25 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 25 = 13 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_25 : A029155 25 = 13 := by rw [hr1]; exact o1_25
  have o1_26 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 26 = 22 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_26 : A029155 26 = 22 := by rw [hr1]; exact o1_26
  have o1_27 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 27 = 22 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_27 : A029155 27 = 22 := by rw [hr1]; exact o1_27
  have o1_28 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] 28 = 22 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r1_28 : A029155 28 = 22 := by rw [hr1]; exact o1_28
  have hr2 : ∀ n, A029164 n = SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] n := fun _ => rfl
  have o2_0 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_0 : A029164 0 = 1 := by rw [hr2]; exact o2_0
  have o2_1 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_1 : A029164 1 = 0 := by rw [hr2]; exact o2_1
  have o2_2 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 2 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_2 : A029164 2 = 1 := by rw [hr2]; exact o2_2
  have o2_3 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_3 : A029164 3 = 1 := by rw [hr2]; exact o2_3
  have o2_4 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 4 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_4 : A029164 4 = 1 := by rw [hr2]; exact o2_4
  have o2_5 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 5 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_5 : A029164 5 = 1 := by rw [hr2]; exact o2_5
  have o2_6 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 6 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_6 : A029164 6 = 2 := by rw [hr2]; exact o2_6
  have o2_7 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 7 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_7 : A029164 7 = 1 := by rw [hr2]; exact o2_7
  have o2_8 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 8 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_8 : A029164 8 = 3 := by rw [hr2]; exact o2_8
  have o2_9 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 9 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_9 : A029164 9 = 2 := by rw [hr2]; exact o2_9
  have o2_10 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 10 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_10 : A029164 10 = 3 := by rw [hr2]; exact o2_10
  have o2_11 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 11 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_11 : A029164 11 = 3 := by rw [hr2]; exact o2_11
  have o2_12 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 12 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_12 : A029164 12 = 5 := by rw [hr2]; exact o2_12
  have o2_13 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 13 = 3 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_13 : A029164 13 = 3 := by rw [hr2]; exact o2_13
  have o2_14 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 14 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_14 : A029164 14 = 6 := by rw [hr2]; exact o2_14
  have o2_15 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 15 = 5 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_15 : A029164 15 = 5 := by rw [hr2]; exact o2_15
  have o2_16 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 16 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_16 : A029164 16 = 7 := by rw [hr2]; exact o2_16
  have o2_17 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 17 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_17 : A029164 17 = 6 := by rw [hr2]; exact o2_17
  have o2_18 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 18 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_18 : A029164 18 = 9 := by rw [hr2]; exact o2_18
  have o2_19 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 19 = 7 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_19 : A029164 19 = 7 := by rw [hr2]; exact o2_19
  have o2_20 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 20 = 11 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_20 : A029164 20 = 11 := by rw [hr2]; exact o2_20
  have o2_21 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 21 = 9 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_21 : A029164 21 = 9 := by rw [hr2]; exact o2_21
  have o2_22 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 22 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_22 : A029164 22 = 12 := by rw [hr2]; exact o2_22
  have o2_23 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 23 = 11 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_23 : A029164 23 = 11 := by rw [hr2]; exact o2_23
  have o2_24 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 24 = 16 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_24 : A029164 24 = 16 := by rw [hr2]; exact o2_24
  have o2_25 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 25 = 12 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_25 : A029164 25 = 12 := by rw [hr2]; exact o2_25
  have o2_26 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 26 = 18 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_26 : A029164 26 = 18 := by rw [hr2]; exact o2_26
  have o2_27 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 27 = 16 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_27 : A029164 27 = 16 := by rw [hr2]; exact o2_27
  have o2_28 : SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] 28 = 20 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have r2_28 : A029164 28 = 20 := by rw [hr2]; exact o2_28
  have step : ∀ k, A029300.P14221668752805489008.a k =
      A025853 k + (A029155 k - A029164 k) := by
    intro k
    unfold A029300.P14221668752805489008.a 
    simp only [SequenceMachineLib.memo_apply]
    try ring
  have v0 : A029300.P14221668752805489008.a 0 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v1 : A029300.P14221668752805489008.a 1 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v2 : A029300.P14221668752805489008.a 2 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v3 : A029300.P14221668752805489008.a 3 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v4 : A029300.P14221668752805489008.a 4 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v5 : A029300.P14221668752805489008.a 5 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v6 : A029300.P14221668752805489008.a 6 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v7 : A029300.P14221668752805489008.a 7 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v8 : A029300.P14221668752805489008.a 8 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v9 : A029300.P14221668752805489008.a 9 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v10 : A029300.P14221668752805489008.a 10 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v11 : A029300.P14221668752805489008.a 11 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v12 : A029300.P14221668752805489008.a 12 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v13 : A029300.P14221668752805489008.a 13 = 0 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v14 : A029300.P14221668752805489008.a 14 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v15 : A029300.P14221668752805489008.a 15 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v16 : A029300.P14221668752805489008.a 16 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v17 : A029300.P14221668752805489008.a 17 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v18 : A029300.P14221668752805489008.a 18 = 6 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v19 : A029300.P14221668752805489008.a 19 = 1 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v20 : A029300.P14221668752805489008.a 20 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v21 : A029300.P14221668752805489008.a 21 = 6 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v22 : A029300.P14221668752805489008.a 22 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v23 : A029300.P14221668752805489008.a 23 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v24 : A029300.P14221668752805489008.a 24 = 10 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v25 : A029300.P14221668752805489008.a 25 = 2 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v26 : A029300.P14221668752805489008.a 26 = 6 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v27 : A029300.P14221668752805489008.a 27 = 10 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have v28 : A029300.P14221668752805489008.a 28 = 4 := by rw [step]; norm_num [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r0_12, r0_13, r0_14, r0_15, r0_16, r0_17, r0_18, r0_19, r0_20, r0_21, r0_22, r0_23, r0_24, r0_25, r0_26, r0_27, r0_28, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r1_12, r1_13, r1_14, r1_15, r1_16, r1_17, r1_18, r1_19, r1_20, r1_21, r1_22, r1_23, r1_24, r1_25, r1_26, r1_27, r1_28, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15, r2_16, r2_17, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_24, r2_25, r2_26, r2_27, r2_28]
  have o0 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 0 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o1 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 1 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o2 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 2 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o3 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 3 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o4 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 4 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o5 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 5 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o6 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 6 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o7 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 7 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o8 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 8 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o9 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 9 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o10 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 10 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o11 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 11 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o12 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 12 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o13 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 13 = 0 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o14 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 14 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o15 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 15 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o16 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 16 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o17 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 17 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o18 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 18 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o19 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 19 = 1 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o20 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 20 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o21 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 21 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o22 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 22 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o23 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 23 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o24 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 24 = 10 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o25 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 25 = 2 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o26 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 26 = 6 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o27 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 27 = 10 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have o28 : SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] 28 = 4 := by
    rw [SequenceProof.RatGF.ogf_eq_vals]; decide +kernel
  have hA : ∀ n, A029300.P14221668752805489008.a n = SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] n := by
    intro n
    refine SequenceProof.eq_of_lags _ (SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1]) [0, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 1, 0, -1, -1, 0, 1, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 0, -1] 29 (by simp) (fun m => ?_) (fun m => ?_) (fun n hn => ?_) n
    · have h0 := step (m + 29)
      have h1 := step (m + 28)
      have h2 := step (m + 27)
      have h3 := step (m + 26)
      have h4 := step (m + 25)
      have h5 := step (m + 24)
      have h6 := step (m + 23)
      have h7 := step (m + 22)
      have h8 := step (m + 21)
      have h9 := step (m + 20)
      have h10 := step (m + 19)
      have h11 := step (m + 18)
      have h12 := step (m + 17)
      have h13 := step (m + 16)
      have h14 := step (m + 15)
      have h15 := step (m + 14)
      have h16 := step (m + 13)
      have h17 := step (m + 12)
      have h18 := step (m + 11)
      have h19 := step (m + 10)
      have h20 := step (m + 9)
      have h21 := step (m + 8)
      have h22 := step (m + 7)
      have h23 := step (m + 6)
      have h24 := step (m + 5)
      have h25 := step (m + 4)
      have h26 := step (m + 3)
      have h27 := step (m + 2)
      have h28 := step (m + 1)
      have h29 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
      simp only [hr0, hr1, hr2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
      have q0_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1] [1, 0, 0, 0, 0, 0, -1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] rfl rfl rfl (m + 29) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega] at q0_0
      have q1_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1] [1, 0, 1, 0, 1, 0, 1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] rfl rfl rfl (m + 29) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega] at q1_0
      have q2_0 := SequenceMachineLib.ogf_eq_lags_mul [1] [1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1] [1, 0, 1, 0, 1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] rfl rfl rfl (m + 29) (by simp) (by simp)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega] at q2_0
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega]
      linear_combination (1) * h0 + (-1) * h3 + (-1) * h6 + (-1) * h8 + (1) * h9 + (1) * h11 + (-1) * h12 + (1) * h14 + (1) * h15 + (-1) * h17 + (1) * h18 + (1) * h20 + (-1) * h21 + (-1) * h23 + (-1) * h26 + (1) * h29 + (1) * q0_0 + (1) * q1_0 + (-1) * q2_0
    · rw [SequenceMachineLib.ogf_eq_lags _ _ (m + 29) (by simp) (by simp)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 29 - 1 = m + 28 by omega, show m + 29 - 2 = m + 27 by omega, show m + 29 - 3 = m + 26 by omega, show m + 29 - 4 = m + 25 by omega, show m + 29 - 5 = m + 24 by omega, show m + 29 - 6 = m + 23 by omega, show m + 29 - 7 = m + 22 by omega, show m + 29 - 8 = m + 21 by omega, show m + 29 - 9 = m + 20 by omega, show m + 29 - 10 = m + 19 by omega, show m + 29 - 11 = m + 18 by omega, show m + 29 - 12 = m + 17 by omega, show m + 29 - 13 = m + 16 by omega, show m + 29 - 14 = m + 15 by omega, show m + 29 - 15 = m + 14 by omega, show m + 29 - 16 = m + 13 by omega, show m + 29 - 17 = m + 12 by omega, show m + 29 - 18 = m + 11 by omega, show m + 29 - 19 = m + 10 by omega, show m + 29 - 20 = m + 9 by omega, show m + 29 - 21 = m + 8 by omega, show m + 29 - 22 = m + 7 by omega, show m + 29 - 23 = m + 6 by omega, show m + 29 - 24 = m + 5 by omega, show m + 29 - 25 = m + 4 by omega, show m + 29 - 26 = m + 3 by omega, show m + 29 - 27 = m + 2 by omega, show m + 29 - 28 = m + 1 by omega, show m + 29 - 29 = m by omega]
      ring
    · interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28]
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 1] rfl (P := (1)) (Q := ((1 - X ^ 3) * (1 - X ^ 6) * (1 - X ^ 8) * (1 - X ^ 12)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A029300, hA]
