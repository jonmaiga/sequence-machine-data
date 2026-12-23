import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(6*n)/3]+2` -/
theorem A047261.P8782085662700705688.correct : A047261.P8782085662700705688.Spec := by
  intro n
  have hf0 : A047261.P8782085662700705688.f1 0 = 0 := by
    norm_num [A047261.P8782085662700705688.f1, SequenceMachineLib.digitalRoot]
  have hdr : ∀ k : ℕ, k ≠ 0 → SequenceMachineLib.digitalRoot (6 * (k : ℤ)) = 1 + (6 * k - 1) % 9 := by
    intro k hk
    have hk0 : (6 * (k : ℤ)) ≠ 0 := by simp [hk]
    have hna : (6 * (k : ℤ)).natAbs = 6 * k := by
      have hcast : (6 * (k : ℤ)) = (((6 * k : ℕ) : ℤ)) := by push_cast; ring
      rw [hcast, Int.natAbs_natCast]
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hk0, hna]
  have hf1 : A047261.P8782085662700705688.f1 1 = 2 := by
    simp only [A047261.P8782085662700705688.f1, SequenceMachineLib.memo_apply]
    rw [hdr 1 (by norm_num)]
    norm_num
  have hf2 : A047261.P8782085662700705688.f1 2 = 1 := by
    simp only [A047261.P8782085662700705688.f1, SequenceMachineLib.memo_apply]
    rw [hdr 2 (by norm_num)]
    norm_num
  have hf3 : A047261.P8782085662700705688.f1 3 = 3 := by
    simp only [A047261.P8782085662700705688.f1, SequenceMachineLib.memo_apply]
    rw [hdr 3 (by norm_num)]
    norm_num
  have hf_periodic : ∀ j : ℕ, 1 ≤ j → A047261.P8782085662700705688.f1 (j + 3) = A047261.P8782085662700705688.f1 j := by
    intro j hj
    simp only [A047261.P8782085662700705688.f1, SequenceMachineLib.memo_apply]
    rw [hdr (j + 3) (by omega), hdr j (by omega)]
    have hmod : (6 * (j + 3) - 1) % 9 = (6 * j - 1) % 9 := by omega
    rw [hmod]
  have hb_succ : ∀ k : ℕ, A047261.P8782085662700705688.a (k + 1) = A047261.P8782085662700705688.a k + A047261.P8782085662700705688.f1 (k + 1) := by
    intro k
    simp only [A047261.P8782085662700705688.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hb_pred : ∀ m : ℕ, 1 ≤ m → A047261.P8782085662700705688.a m = A047261.P8782085662700705688.a (m - 1) + A047261.P8782085662700705688.f1 m := by
    intro m hm
    have h := hb_succ (m - 1)
    rwa [show m - 1 + 1 = m by omega] at h
  have hb0 : A047261.P8782085662700705688.a 0 = 2 := by
    simp [A047261.P8782085662700705688.a, hf0]
  have hb1 : A047261.P8782085662700705688.a 1 = 4 := by
    have h : A047261.P8782085662700705688.a 1 = A047261.P8782085662700705688.a 0 + A047261.P8782085662700705688.f1 1 := hb_pred 1 (by norm_num)
    rw [hb0, hf1] at h
    norm_num at h
    exact h
  have hb2 : A047261.P8782085662700705688.a 2 = 5 := by
    have h : A047261.P8782085662700705688.a 2 = A047261.P8782085662700705688.a 1 + A047261.P8782085662700705688.f1 2 := hb_pred 2 (by norm_num)
    rw [hb1, hf2] at h
    norm_num at h
    exact h
  have hb3 : A047261.P8782085662700705688.a 3 = 8 := by
    have h : A047261.P8782085662700705688.a 3 = A047261.P8782085662700705688.a 2 + A047261.P8782085662700705688.f1 3 := hb_pred 3 (by norm_num)
    rw [hb2, hf3] at h
    norm_num at h
    exact h
  have hs0 : A047261.P2974273248751901373.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    show SequenceMachineLib.rec ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 2
    simp [h]
  have hs1 : A047261.P2974273248751901373.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    show SequenceMachineLib.rec ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4
    simp [h]
  have hs2 : A047261.P2974273248751901373.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    show SequenceMachineLib.rec ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    simp [h]
  have hs3 : A047261.P2974273248751901373.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    show SequenceMachineLib.rec ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 8
    simp [h]
  have hrec : ∀ n : ℕ, 4 ≤ n → A047261.P2974273248751901373.a n = A047261.P2974273248751901373.a (n - 1) + A047261.P2974273248751901373.a (n - 3) - A047261.P2974273248751901373.a (n - 4) := by
    intro n hn
    have hlen : ([2, 4, 5, 8] : List ℤ).length ≤ n := by
      have hl : ([2, 4, 5, 8] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have e1 : n - 1 < n := by omega
    have e2 : n - 3 < n := by omega
    have e3 : n - 4 < n := by omega
    dsimp only at h
    rw [if_pos e1, if_pos e2, if_pos e3] at h
    exact h
  have key : ∀ n : ℕ, A047261.P8782085662700705688.a n = (A047261.P2974273248751901373.a n : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : 4 ≤ n
      · have hb_step : A047261.P8782085662700705688.a n = A047261.P8782085662700705688.a (n - 1) + A047261.P8782085662700705688.f1 n := hb_pred n (by omega)
        have hf_step : A047261.P8782085662700705688.f1 n = A047261.P8782085662700705688.f1 (n - 3) := by
          have h := hf_periodic (n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at h
        have hb_step3 : A047261.P8782085662700705688.a (n - 3) = A047261.P8782085662700705688.a (n - 4) + A047261.P8782085662700705688.f1 (n - 3) := by
          have h := hb_pred (n - 3) (by omega)
          rwa [show n - 3 - 1 = n - 4 by omega] at h
        rw [hb_step, hrec n hn4]
        push_cast
        rw [← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega), hf_step, hb_step3]
        ring
      · have hnlt : n < 4 := by omega
        interval_cases n
        · rw [hb0, hs0]
          norm_num
        · rw [hb1, hs1]
          norm_num
        · rw [hb2, hs2]
          norm_num
        · rw [hb3, hs3]
          norm_num
  rw [key n]
  simp [A047261]
