import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)/a(a(n-1))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4, a(4)=1` -/
theorem A047279.P17565905955470735263.correct : A047279.P17565905955470735263.Spec := by
  have hf0s : P17565905955470735263.f1 0 = 0 := by
    simp [P17565905955470735263.f1, SequenceMachineLib.rec_of_lt]
  have hf1s : P17565905955470735263.f1 1 = 1 := by
    simp [P17565905955470735263.f1, SequenceMachineLib.rec_of_lt]
  have hf2s : P17565905955470735263.f1 2 = 1 := by
    simp [P17565905955470735263.f1, SequenceMachineLib.rec_of_lt]
  have hf3s : P17565905955470735263.f1 3 = 4 := by
    simp [P17565905955470735263.f1, SequenceMachineLib.rec_of_lt]
  have hf4s : P17565905955470735263.f1 4 = 1 := by
    simp [P17565905955470735263.f1, SequenceMachineLib.rec_of_lt]
  have hB0s : P18291416891113894150.a 0 = 0 := by
    simp [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
  have hB1s : P18291416891113894150.a 1 = 1 := by
    simp [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
  have hB2s : P18291416891113894150.a 2 = 2 := by
    simp [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
  have hB3s : P18291416891113894150.a 3 = 6 := by
    simp [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
  have hB4s : P18291416891113894150.a 4 = 7 := by
    simp [P18291416891113894150.a, SequenceMachineLib.rec_of_lt]
  have hf_rec : ∀ n : ℕ, 5 ≤ n → P17565905955470735263.f1 n =
      P17565905955470735263.f1 (n - 4) /
        (if (SequenceMachineLib.roundAway (P17565905955470735263.f1 (n - 1))).toNat < n then
          P17565905955470735263.f1
            (SequenceMachineLib.roundAway (P17565905955470735263.f1 (n - 1))).toNat else 0) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 4, 1] : List ℚ)
      (fun n f1 => f1 (n - 4) /
        f1 (SequenceMachineLib.roundAway (f1 (n - 1))).toNat)
      (n := n) (by simpa using hn)
    have h2 : P17565905955470735263.f1 n =
        (fun i => if i < n then P17565905955470735263.f1 i else 0) (n - 4) /
          (fun i => if i < n then P17565905955470735263.f1 i else 0)
            ((SequenceMachineLib.roundAway
              ((fun i => if i < n then P17565905955470735263.f1 i else 0) (n - 1))).toNat) := h
    rw [h2]
    dsimp only
    rw [if_pos (show n - 4 < n by omega), if_pos (show n - 1 < n by omega)]
  have hB_rec : ∀ n : ℕ, 5 ≤ n → P18291416891113894150.a n =
      P18291416891113894150.a (n - 1) + P18291416891113894150.a (n - 4) -
        P18291416891113894150.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (n := n) (by simpa using hn)
    have h2 : P18291416891113894150.a n =
        (fun i => if i < n then P18291416891113894150.a i else 0) (n - 1) +
          (fun i => if i < n then P18291416891113894150.a i else 0) (n - 4) -
          (fun i => if i < n then P18291416891113894150.a i else 0) (n - 5) := h
    rw [h2]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
      if_pos (show n - 5 < n by omega)]
  have hf_char : ∀ n : ℕ, P17565905955470735263.f1 n =
      if n = 0 then (0 : ℚ) else if n % 4 = 3 then 4 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hsmall : n < 5
      · interval_cases n <;> norm_num [hf0s, hf1s, hf2s, hf3s, hf4s]
      · have hn5 : 5 ≤ n := by omega
        have hmod : (n - 4) % 4 = n % 4 := by omega
        have hne4 : n - 4 ≠ 0 := by omega
        have hne_n : n ≠ 0 := by omega
        have hne_n1 : n - 1 ≠ 0 := by omega
        have ih_n1 := ih (n - 1) (by omega)
        have ih_n4 := ih (n - 4) (by omega)
        by_cases h3 : (n - 1) % 4 = 3
        · have hf_n1 : P17565905955470735263.f1 (n - 1) = 4 := by
            rw [ih_n1]
            simp [hne_n1, h3]
          have hround : SequenceMachineLib.roundAway
              (P17565905955470735263.f1 (n - 1)) = 4 := by
            rw [hf_n1]
            norm_num [SequenceMachineLib.roundAway]
          have hk : (SequenceMachineLib.roundAway
              (P17565905955470735263.f1 (n - 1))).toNat = 4 := by
            simp [hround]
          have hklt : (SequenceMachineLib.roundAway
              (P17565905955470735263.f1 (n - 1))).toNat < n := by
            rw [hk]
            omega
          rw [hf_rec n hn5, if_pos hklt, hk, hf4s, ih_n4]
          simp [hne4, hne_n, hmod]
        · have hf_n1 : P17565905955470735263.f1 (n - 1) = 1 := by
            rw [ih_n1]
            simp [hne_n1, h3]
          have hround : SequenceMachineLib.roundAway
              (P17565905955470735263.f1 (n - 1)) = 1 := by
            rw [hf_n1]
            norm_num [SequenceMachineLib.roundAway]
          have hk : (SequenceMachineLib.roundAway
              (P17565905955470735263.f1 (n - 1))).toNat = 1 := by
            simp [hround]
          have hklt : (SequenceMachineLib.roundAway
              (P17565905955470735263.f1 (n - 1))).toNat < n := by
            rw [hk]
            omega
          rw [hf_rec n hn5, if_pos hklt, hk, hf1s, ih_n4]
          simp [hne4, hne_n, hmod]
  have hdiff : ∀ n : ℕ, P17565905955470735263.f1 (n + 1) =
      (P18291416891113894150.a (n + 1) : ℚ) - (P18291416891113894150.a n : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hsmall : n < 4
      · interval_cases n <;>
          norm_num [hf0s, hf1s, hf2s, hf3s, hf4s, hB0s, hB1s, hB2s, hB3s, hB4s]
      · have hn4 : 4 ≤ n := by omega
        have hBrec := hB_rec (n + 1) (by omega)
        have e1 : n + 1 - 1 = n := by omega
        have e2 : n + 1 - 4 = n - 3 := by omega
        have e3 : n + 1 - 5 = n - 4 := by omega
        rw [e1, e2, e3] at hBrec
        have hBq : (P18291416891113894150.a (n + 1) : ℚ) -
            (P18291416891113894150.a n : ℚ) =
            (P18291416891113894150.a (n - 3) : ℚ) -
              (P18291416891113894150.a (n - 4) : ℚ) := by
          have hcast : (P18291416891113894150.a (n + 1) : ℚ) =
              (P18291416891113894150.a n : ℚ) +
                (P18291416891113894150.a (n - 3) : ℚ) -
                (P18291416891113894150.a (n - 4) : ℚ) := by
            simp [hBrec]
          rw [hcast]
          ring
        have hf_eq : P17565905955470735263.f1 (n + 1) =
            P17565905955470735263.f1 (n - 3) := by
          rw [hf_char (n + 1), hf_char (n - 3)]
          have hmod : (n + 1) % 4 = (n - 3) % 4 := by omega
          have hne1 : n + 1 ≠ 0 := by omega
          have hne3 : n - 3 ≠ 0 := by omega
          simp [hmod, hne1, hne3]
        have ih' := ih (n - 4) (by omega)
        have e4 : n - 4 + 1 = n - 3 := by omega
        rw [e4] at ih'
        rw [hf_eq, ih']
        exact hBq.symm
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P17565905955470735263.f1 j) =
      (P18291416891113894150.a n : ℚ) := by
    intro n
    induction n with
    | zero =>
        simp [hf0s, hB0s]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, hdiff n]
        ring
  intro n
  have ha : P17565905955470735263.a n =
      ∑ j ∈ Finset.range (n + 1), P17565905955470735263.f1 j := by
    simp [P17565905955470735263.a]
  rw [ha, hsum n]
  simp [A047279]
