import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A016873(n)%A088227(n+1)` -/
theorem A047322.P4181032064111932793.correct : A047322.P4181032064111932793.Spec := by
  intro n
  have hCrec : ∀ k : ℕ, 5 ≤ k →
      A047322.P466462821680906753.a k =
      A047322.P466462821680906753.a (k - 1) +
      A047322.P466462821680906753.a (k - 4) -
      A047322.P466462821680906753.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simp; omega)
    simp only [A047322.P466462821680906753.a]
    rw [h]
    simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
  have hC0 : A047322.P466462821680906753.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simp only [A047322.P466462821680906753.a]
    simpa using h
  have hC1 : A047322.P466462821680906753.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simp only [A047322.P466462821680906753.a]
    simpa using h
  have hC2 : A047322.P466462821680906753.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simp only [A047322.P466462821680906753.a]
    simpa using h
  have hC3 : A047322.P466462821680906753.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simp only [A047322.P466462821680906753.a]
    simpa using h
  have hC4 : A047322.P466462821680906753.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simp only [A047322.P466462821680906753.a]
    simpa using h
  have ho0 : SequenceMachineLib.ogf [2, 4, 1, 4, 2] [1, -1, 0, 0, -1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]
    simp
  have ho1 : SequenceMachineLib.ogf [2, 4, 1, 4, 2] [1, -1, 0, 0, -1, 1] 1 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ho0]
  have ho2 : SequenceMachineLib.ogf [2, 4, 1, 4, 2] [1, -1, 0, 0, -1, 1] 2 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ho0, ho1]
  have ho3 : SequenceMachineLib.ogf [2, 4, 1, 4, 2] [1, -1, 0, 0, -1, 1] 3 = 11 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ho0, ho1, ho2]
  have ho4 : SequenceMachineLib.ogf [2, 4, 1, 4, 2] [1, -1, 0, 0, -1, 1] 4 = 15 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ho0, ho1, ho2, ho3]
  have hB0 : A088227.P2803951231169548107.a 0 = 2 := by
    simp only [A088227.P2803951231169548107.a, SequenceMachineLib.memo_apply]
    exact ho0
  have hB1 : A088227.P2803951231169548107.a 1 = 6 := by
    simp only [A088227.P2803951231169548107.a, SequenceMachineLib.memo_apply]
    exact ho1
  have hB2 : A088227.P2803951231169548107.a 2 = 7 := by
    simp only [A088227.P2803951231169548107.a, SequenceMachineLib.memo_apply]
    exact ho2
  have hB3 : A088227.P2803951231169548107.a 3 = 11 := by
    simp only [A088227.P2803951231169548107.a, SequenceMachineLib.memo_apply]
    exact ho3
  have hB4 : A088227.P2803951231169548107.a 4 = 15 := by
    simp only [A088227.P2803951231169548107.a, SequenceMachineLib.memo_apply]
    exact ho4
  have hBrec : ∀ k : ℕ, 5 ≤ k →
      A088227.P2803951231169548107.a k =
      A088227.P2803951231169548107.a (k - 1) +
      A088227.P2803951231169548107.a (k - 4) -
      A088227.P2803951231169548107.a (k - 5) := by
    intro k hk
    simp only [A088227.P2803951231169548107.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.ogf_eq_lags _ _ k (by simp; omega) (by simp; omega)]
    simp [Finset.sum_range_succ] <;> ring
  have hsum : ∀ k : ℕ,
      A088227.P2803951231169548107.a k +
      A047322.P466462821680906753.a k = 5 * (k : ℤ) + 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk : 5 ≤ k
      · rw [hBrec k hk, hCrec k hk]
        have ih1 := IH (k - 1) (by omega)
        have ih4 := IH (k - 4) (by omega)
        have ih5 := IH (k - 5) (by omega)
        omega
      · have hk5 : k < 5 := by omega
        interval_cases k <;> norm_num [hB0, hB1, hB2, hB3, hB4, hC0, hC1, hC2, hC3, hC4]
  have hCform : ∀ k : ℕ,
      A047322.P466462821680906753.a k =
      7 * ((k / 4 : ℕ) : ℤ) +
      (if k % 4 = 0 then 0 else if k % 4 = 1 then 1 else if k % 4 = 2 then 5 else 6) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk : 5 ≤ k
      · rw [hCrec k hk, IH (k - 1) (by omega), IH (k - 4) (by omega), IH (k - 5) (by omega)]
        rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hm | hm | hm | hm
        · have m1 : (k - 1) % 4 = 3 := by omega
          have m4 : (k - 4) % 4 = 0 := by omega
          have m5 : (k - 5) % 4 = 3 := by omega
          simp [hm, m1, m4, m5] <;> omega
        · have m1 : (k - 1) % 4 = 0 := by omega
          have m4 : (k - 4) % 4 = 1 := by omega
          have m5 : (k - 5) % 4 = 0 := by omega
          simp [hm, m1, m4, m5] <;> omega
        · have m1 : (k - 1) % 4 = 1 := by omega
          have m4 : (k - 4) % 4 = 2 := by omega
          have m5 : (k - 5) % 4 = 1 := by omega
          simp [hm, m1, m4, m5] <;> omega
        · have m1 : (k - 1) % 4 = 2 := by omega
          have m4 : (k - 4) % 4 = 3 := by omega
          have m5 : (k - 5) % 4 = 2 := by omega
          simp [hm, m1, m4, m5] <;> omega
      · have hk5 : k < 5 := by omega
        interval_cases k <;> norm_num [hC0, hC1, hC2, hC3, hC4]
  have hCnn : ∀ k : ℕ, 0 ≤ A047322.P466462821680906753.a k := by
    intro k
    rw [hCform k]
    split_ifs <;> omega
  have hClt : ∀ k : ℕ,
      2 * A047322.P466462821680906753.a k < 5 * (k : ℤ) + 2 := by
    intro k
    rw [hCform k]
    split_ifs <;> omega
  have hsumn := hsum n
  have hnn := hCnn n
  have hlt := hClt n
  have hBpos : 0 < A088227.P2803951231169548107.a n := by omega
  have hCltB : A047322.P466462821680906753.a n <
      A088227.P2803951231169548107.a n := by omega
  simp only [A047322.P4181032064111932793.a, SequenceMachineLib.memo_apply,
    A047322, Nat.add_sub_cancel, A016873,
    A016873.P366335242068170250.a, A088227]
  have hBcast : ((A088227.P2803951231169548107.a n).toNat : ℤ) =
      A088227.P2803951231169548107.a n := by omega
  have hCcast : ((A047322.P466462821680906753.a n).toNat : ℤ) =
      A047322.P466462821680906753.a n := by omega
  have hnat : 5 * n + 2 =
      (A088227.P2803951231169548107.a n).toNat +
      (A047322.P466462821680906753.a n).toNat := by omega
  have hnatlt : (A047322.P466462821680906753.a n).toNat <
      (A088227.P2803951231169548107.a n).toNat := by omega
  rw [← hBcast, ← hCcast]
  show (((5 * n + 2) % (A088227.P2803951231169548107.a n).toNat : ℕ) : ℤ) =
    (((A047322.P466462821680906753.a n).toNat : ℕ) : ℤ)
  simp [hnat, Nat.mod_eq_of_lt hnatlt]
