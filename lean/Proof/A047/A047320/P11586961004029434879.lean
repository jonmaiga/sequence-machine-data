import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5/a(a(n-3))]` with `a(0)=0, a(1)=5, a(2)=1, a(3)=1, a(4)=5` -/
theorem A047320.P11586961004029434879.correct : A047320.P11586961004029434879.Spec := by
  have hround_nat : ∀ m : ℕ, SequenceMachineLib.roundAway ((m : ℚ)) = (m : ℤ) := by
    intro m
    have hm : (0 : ℚ) ≤ (m : ℚ) := by positivity
    unfold SequenceMachineLib.roundAway
    rw [if_pos hm, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf : ∀ j, P11586961004029434879.f1 j =
      if j = 0 then (0 : ℚ) else if j % 3 = 1 then (5 : ℚ) else 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj5 : j < 5
      · interval_cases j
        · unfold P11586961004029434879.f1
          rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 5, 1, 1, 5] : List ℚ).length by decide)]
          rfl
        · unfold P11586961004029434879.f1
          rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 5, 1, 1, 5] : List ℚ).length by decide)]
          rfl
        · unfold P11586961004029434879.f1
          rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 5, 1, 1, 5] : List ℚ).length by decide)]
          rfl
        · unfold P11586961004029434879.f1
          rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 5, 1, 1, 5] : List ℚ).length by decide)]
          rfl
        · unfold P11586961004029434879.f1
          rw [SequenceMachineLib.rec_of_lt _ _ (show (4 : ℕ) < ([0, 5, 1, 1, 5] : List ℚ).length by decide)]
          rfl
      · have hjge : 5 ≤ j := by omega
        have hstep : P11586961004029434879.f1 j =
            5 / (fun i => if i < j then P11586961004029434879.f1 i else 0)
              ((SequenceMachineLib.roundAway
                ((fun i => if i < j then P11586961004029434879.f1 i else 0) (j - 3))).toNat) := by
          show SequenceMachineLib.rec [0, 5, 1, 1, 5]
              (fun n f1 => 5 / f1 (SequenceMachineLib.roundAway (f1 (n - 3))).toNat) j =
            5 / (fun i => if i < j then P11586961004029434879.f1 i else 0)
              ((SequenceMachineLib.roundAway
                ((fun i => if i < j then P11586961004029434879.f1 i else 0) (j - 3))).toNat)
          rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hjge)]
          rfl
        have hin : (fun i => if i < j then P11586961004029434879.f1 i else 0) (j - 3) =
            P11586961004029434879.f1 (j - 3) := by
          simp [show j - 3 < j by omega]
        by_cases hmod : j % 3 = 1
        · have hfj3 : P11586961004029434879.f1 (j - 3) = 5 := by
            rw [ih (j - 3) (by omega)]
            have hm : (j - 3) % 3 = 1 := by omega
            have hne : j - 3 ≠ 0 := by omega
            simp [hne, hm]
          have hr : SequenceMachineLib.roundAway (5 : ℚ) = (5 : ℤ) := by
            simpa using hround_nat 5
          have hout : (fun i => if i < j then P11586961004029434879.f1 i else 0) 5 =
              P11586961004029434879.f1 5 := by
            simp [show (5 : ℕ) < j by omega]
          rw [hstep, hin, hfj3, hr, show ((5 : ℤ).toNat) = 5 by rfl, hout, ih 5 (by omega)]
          simp [show j ≠ 0 by omega, hmod]
        · have hfj3 : P11586961004029434879.f1 (j - 3) = 1 := by
            rw [ih (j - 3) (by omega)]
            have hm : (j - 3) % 3 ≠ 1 := by omega
            have hne : j - 3 ≠ 0 := by omega
            simp [hne, hm]
          have hr : SequenceMachineLib.roundAway (1 : ℚ) = (1 : ℤ) := by
            simpa using hround_nat 1
          have hout : (fun i => if i < j then P11586961004029434879.f1 i else 0) 1 =
              P11586961004029434879.f1 1 := by
            simp [show (1 : ℕ) < j by omega]
          rw [hstep, hin, hfj3, hr, show ((1 : ℤ).toNat) = 1 by rfl, hout, ih 1 (by omega)]
          simp [show j ≠ 0 by omega, hmod]
  have ha : ∀ k, P11586961004029434879.a k =
      ∑ j ∈ Finset.range (k + 1), P11586961004029434879.f1 j := by
    intro k
    unfold P11586961004029434879.a
    simp only [SequenceMachineLib.memo_apply]
  have ha_step : ∀ n, 1 ≤ n ->
      P11586961004029434879.a n = P11586961004029434879.a (n - 1) + P11586961004029434879.f1 n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [ha (m + 1), ha m, Finset.sum_range_succ]
  have hb_step : ∀ n, 4 ≤ n ->
      A047320.P2280778315708017815.a n =
        A047320.P2280778315708017815.a (n - 1) + A047320.P2280778315708017815.a (n - 3) -
          A047320.P2280778315708017815.a (n - 4) := by
    intro n hn
    show SequenceMachineLib.rec [0, 5, 6, 7]
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec [0, 5, 6, 7]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
        SequenceMachineLib.rec [0, 5, 6, 7]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
        SequenceMachineLib.rec [0, 5, 6, 7]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hb0 : A047320.P2280778315708017815.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 5, 6, 7] : List ℤ).length by decide)]
    rfl
  have hb1 : A047320.P2280778315708017815.a 1 = 5 := by
    show SequenceMachineLib.rec [0, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 5, 6, 7] : List ℤ).length by decide)]
    rfl
  have hb2 : A047320.P2280778315708017815.a 2 = 6 := by
    show SequenceMachineLib.rec [0, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 6
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 5, 6, 7] : List ℤ).length by decide)]
    rfl
  have hb3 : A047320.P2280778315708017815.a 3 = 7 := by
    show SequenceMachineLib.rec [0, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 7
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 5, 6, 7] : List ℤ).length by decide)]
    rfl
  intro n
  show P11586961004029434879.a n =
    ((A047320.P2280778315708017815.a n : ℤ) : ℚ)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : n < 4
    · interval_cases n <;>
        norm_num [ha, hf, hb0, hb1, hb2, hb3, Finset.sum_range_succ]
    · have hn4' : 4 ≤ n := by omega
      have h1 : P11586961004029434879.a n =
          P11586961004029434879.a (n - 1) + P11586961004029434879.f1 n :=
        ha_step n (by omega)
      have h2 : ((A047320.P2280778315708017815.a n : ℤ) : ℚ) =
          ((A047320.P2280778315708017815.a (n - 1) : ℤ) : ℚ) +
            ((A047320.P2280778315708017815.a (n - 3) : ℤ) : ℚ) -
            ((A047320.P2280778315708017815.a (n - 4) : ℤ) : ℚ) := by
        exact_mod_cast hb_step n hn4'
      have h3 : P11586961004029434879.a (n - 1) =
          ((A047320.P2280778315708017815.a (n - 1) : ℤ) : ℚ) :=
        ih (n - 1) (by omega)
      have h4 : P11586961004029434879.a (n - 3) =
          ((A047320.P2280778315708017815.a (n - 3) : ℤ) : ℚ) :=
        ih (n - 3) (by omega)
      have h5 : P11586961004029434879.a (n - 4) =
          ((A047320.P2280778315708017815.a (n - 4) : ℤ) : ℚ) :=
        ih (n - 4) (by omega)
      have hfn : P11586961004029434879.f1 n = P11586961004029434879.f1 (n - 3) := by
        rw [hf n, hf (n - 3)]
        have hmod : (n - 3) % 3 = n % 3 := by omega
        have hn0 : n ≠ 0 := by omega
        have hn30 : n - 3 ≠ 0 := by omega
        simp [hn0, hn30, hmod]
      have hdiff : P11586961004029434879.a (n - 3) =
          P11586961004029434879.a (n - 4) + P11586961004029434879.f1 (n - 3) := by
        have h := ha_step (n - 3) (by omega)
        rw [show n - 3 - 1 = n - 4 by omega] at h
        exact h
      linarith
