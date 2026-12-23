import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-a(a(n-1)-1)]` with `a(0)=3, a(1)=1` -/
theorem A047296.P8760351889947517513.correct : A047296.P8760351889947517513.Spec := by
  intro n
  have hf0 : P8760351889947517513.f1 0 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([3, 1] : List ℤ)
      (fun n f1 => 5 - f1 (f1 (n - 1) - 1).toNat) 0 (by decide)
    simpa [P8760351889947517513.f1] using h
  have hf1 : P8760351889947517513.f1 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([3, 1] : List ℤ)
      (fun n f1 => 5 - f1 (f1 (n - 1) - 1).toNat) 1 (by decide)
    simpa [P8760351889947517513.f1] using h
  have hf : ∀ k : ℕ, P8760351889947517513.f1 k =
      if k = 0 then (3 : ℤ) else if k % 3 = 1 then 1 else if k % 3 = 2 then 2 else 4 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simpa using hf0
      · by_cases hk1 : k = 1
        · subst hk1
          simpa using hf1
        · have hk2 : 2 ≤ k := by omega
          have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          have hkm1lt : k - 1 < k := by omega
          have hrec0 := @SequenceMachineLib.rec_of_le ℤ _ ([3, 1] : List ℤ)
            (fun n f1 => 5 - f1 (f1 (n - 1) - 1).toNat) k (by simpa using hk2)
          have hrec0' : P8760351889947517513.f1 k =
              5 - (fun i => if i < k then P8760351889947517513.f1 i else 0)
                (((fun i => if i < k then P8760351889947517513.f1 i else 0) (k - 1) - 1).toNat) := hrec0
          have h_inner : (fun i => if i < k then P8760351889947517513.f1 i else 0) (k - 1) =
              P8760351889947517513.f1 (k - 1) := by
            show (if k - 1 < k then P8760351889947517513.f1 (k - 1) else (0 : ℤ)) =
              P8760351889947517513.f1 (k - 1)
            rw [if_pos hkm1lt]
          rcases hmod with hm | hm | hm
          · have hm_prev : (k - 1) % 3 = 2 := by omega
            have hprev : P8760351889947517513.f1 (k - 1) = 2 := by
              have hih := ih (k - 1) (by omega)
              simpa [show k - 1 ≠ 0 by omega, hm_prev] using hih
            have hidx : (P8760351889947517513.f1 (k - 1) - 1).toNat = 1 := by rw [hprev]; omega
            have hfidx : P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat = 1 := by
              rw [hidx]
              exact hf1
            have hrec_eq : P8760351889947517513.f1 k =
                5 - P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat := by
              have h_outer : (fun i => if i < k then P8760351889947517513.f1 i else 0)
                  ((P8760351889947517513.f1 (k - 1) - 1).toNat) =
                  P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat := by
                show (if (P8760351889947517513.f1 (k - 1) - 1).toNat < k then
                    P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat else (0 : ℤ)) =
                  P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat
                rw [if_pos (by rw [hidx]; omega)]
              rw [hrec0', h_inner, h_outer]
            rw [hrec_eq, hfidx]
            simp [hk0, hm]
          · have hm_prev : (k - 1) % 3 = 0 := by omega
            have hprev : P8760351889947517513.f1 (k - 1) = 4 := by
              have hih := ih (k - 1) (by omega)
              simpa [show k - 1 ≠ 0 by omega, hm_prev] using hih
            have hidx : (P8760351889947517513.f1 (k - 1) - 1).toNat = 3 := by rw [hprev]; omega
            have hf3 : P8760351889947517513.f1 3 = 4 := by
              have hih3 := ih 3 (by omega)
              simpa using hih3
            have hfidx : P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat = 4 := by
              rw [hidx]
              exact hf3
            have hrec_eq : P8760351889947517513.f1 k =
                5 - P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat := by
              have h_outer : (fun i => if i < k then P8760351889947517513.f1 i else 0)
                  ((P8760351889947517513.f1 (k - 1) - 1).toNat) =
                  P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat := by
                show (if (P8760351889947517513.f1 (k - 1) - 1).toNat < k then
                    P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat else (0 : ℤ)) =
                  P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat
                rw [if_pos (by rw [hidx]; omega)]
              rw [hrec0', h_inner, h_outer]
            rw [hrec_eq, hfidx]
            simp [hk0, hm]
          · have hm_prev : (k - 1) % 3 = 1 := by omega
            have hprev : P8760351889947517513.f1 (k - 1) = 1 := by
              have hih := ih (k - 1) (by omega)
              simpa [show k - 1 ≠ 0 by omega, hm_prev] using hih
            have hidx : (P8760351889947517513.f1 (k - 1) - 1).toNat = 0 := by rw [hprev]; omega
            have hfidx : P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat = 3 := by
              rw [hidx]
              exact hf0
            have hrec_eq : P8760351889947517513.f1 k =
                5 - P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat := by
              have h_outer : (fun i => if i < k then P8760351889947517513.f1 i else 0)
                  ((P8760351889947517513.f1 (k - 1) - 1).toNat) =
                  P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat := by
                show (if (P8760351889947517513.f1 (k - 1) - 1).toNat < k then
                    P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat else (0 : ℤ)) =
                  P8760351889947517513.f1 (P8760351889947517513.f1 (k - 1) - 1).toNat
                rw [if_pos (by rw [hidx]; omega)]
              rw [hrec0', h_inner, h_outer]
            rw [hrec_eq, hfidx]
            simp [hk0, hm]
  have hf2 : P8760351889947517513.f1 2 = 2 := by simpa using hf 2
  have hf3 : P8760351889947517513.f1 3 = 4 := by simpa using hf 3
  have hB0 : A047296.P14236419836244817206.a 0 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hB1 : A047296.P14236419836244817206.a 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hB2 : A047296.P14236419836244817206.a 2 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hB3 : A047296.P14236419836244817206.a 3 = 10 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047296.P14236419836244817206.a] using h
  have hBrec : ∀ k : ℕ, 4 ≤ k →
      A047296.P14236419836244817206.a k =
        A047296.P14236419836244817206.a (k - 1) +
          A047296.P14236419836244817206.a (k - 3) -
          A047296.P14236419836244817206.a (k - 4) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047296.P14236419836244817206.a, h1, h3, h4] using h
  have ha_succ : ∀ m : ℕ, 1 ≤ m →
      P8760351889947517513.a m = P8760351889947517513.a (m - 1) + P8760351889947517513.f1 m := by
    intro m hm
    have hm_eq : m - 1 + 1 = m := by omega
    simp only [P8760351889947517513.a, SequenceMachineLib.memo_apply]
    rw [hm_eq, Finset.sum_range_succ]
  have ha0 : P8760351889947517513.a 0 = 3 := by simp [P8760351889947517513.a, hf0]
  have ha1 : P8760351889947517513.a 1 = 4 := by
    have h := ha_succ 1 (by norm_num)
    simpa [ha0, hf1] using h
  have ha2 : P8760351889947517513.a 2 = 6 := by
    have h := ha_succ 2 (by norm_num)
    simpa [ha1, hf2] using h
  have ha3 : P8760351889947517513.a 3 = 10 := by
    have h := ha_succ 3 (by norm_num)
    simpa [ha2, hf3] using h
  have hEq : ∀ k : ℕ, P8760351889947517513.a k =
      A047296.P14236419836244817206.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [ha0, hB0]
        · rw [ha1, hB1]
        · rw [ha2, hB2]
        · rw [ha3, hB3]
      · have hk : 4 ≤ k := by omega
        have h1 := ih (k - 1) (by omega)
        have h3 := ih (k - 3) (by omega)
        have h4 := ih (k - 4) (by omega)
        have hfn : P8760351889947517513.f1 k = P8760351889947517513.f1 (k - 3) := by
          have hmod : (k - 3) % 3 = k % 3 := by omega
          rw [hf k, hf (k - 3)]
          simp [show k ≠ 0 by omega, show k - 3 ≠ 0 by omega, hmod]
        have hdiff : P8760351889947517513.a (k - 3) =
            P8760351889947517513.a (k - 4) + P8760351889947517513.f1 (k - 3) := by
          have h := ha_succ (k - 3) (by omega)
          have heq : k - 3 - 1 = k - 4 := by omega
          rwa [heq] at h
        rw [ha_succ k (by omega), hBrec k hk, ← h1, ← h3, ← h4]
        omega
  simpa [A047296] using hEq n
