import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-a(a(n-2))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=2` -/
theorem A047297.P12617694577874366909.correct : A047297.P12617694577874366909.Spec := by
  intro n
  have hf0 : P12617694577874366909.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 1, 2] : List ℤ)
      (fun n f => 4 - f (f (n - 2)).toNat) 0 (by decide)
    simpa [P12617694577874366909.f1] using h
  have hf1 : P12617694577874366909.f1 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 1, 2] : List ℤ)
      (fun n f => 4 - f (f (n - 2)).toNat) 1 (by decide)
    simpa [P12617694577874366909.f1] using h
  have hf2 : P12617694577874366909.f1 2 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 1, 2] : List ℤ)
      (fun n f => 4 - f (f (n - 2)).toNat) 2 (by decide)
    simpa [P12617694577874366909.f1] using h
  have hf3 : P12617694577874366909.f1 3 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 1, 2] : List ℤ)
      (fun n f => 4 - f (f (n - 2)).toNat) 3 (by decide)
    simpa [P12617694577874366909.f1] using h
  have hf : ∀ k : ℕ, P12617694577874366909.f1 k =
      if k = 0 then (0 : ℤ) else if k % 4 = 1 then 3 else if k % 4 = 3 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · interval_cases k <;> norm_num [hf0, hf1, hf2, hf3]
      · have hk : 4 ≤ k := by omega
        have hstep : P12617694577874366909.f1 k =
            4 - (fun i => if i < k then P12617694577874366909.f1 i else (0 : ℤ))
              ((fun i => if i < k then P12617694577874366909.f1 i else (0 : ℤ)) (k - 2)).toNat := by
          have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 3, 1, 2] : List ℤ)
            (fun n f => 4 - f (f (n - 2)).toNat) k (by simpa using hk)
          simpa [P12617694577874366909.f1] using h
        have ih2 := ih (k - 2) (by omega)
        have hmod : (k - 2) % 4 = 0 ∨ (k - 2) % 4 = 1 ∨ (k - 2) % 4 = 2 ∨ (k - 2) % 4 = 3 := by
          have hlt := Nat.mod_lt (k - 2) (show 0 < 4 by decide)
          omega
        rcases hmod with hm | hm | hm | hm
        · have hval : P12617694577874366909.f1 (k - 2) = (1 : ℤ) := by
            rw [ih2]
            simp [hm, show k - 2 ≠ 0 by omega]
          have hkmod : k % 4 = 2 := by omega
          rw [hstep]
          simp [hval, hf0, hf1, hf2, hf3, hkmod, show k - 2 < k by omega,
            show (1 : ℕ) < k by omega, show (2 : ℕ) < k by omega, show (3 : ℕ) < k by omega,
            show k ≠ 0 by omega]
        · have hval : P12617694577874366909.f1 (k - 2) = (3 : ℤ) := by
            rw [ih2]
            simp [hm, show k - 2 ≠ 0 by omega]
          have hkmod : k % 4 = 3 := by omega
          rw [hstep]
          simp [hval, hf0, hf1, hf2, hf3, hkmod, show k - 2 < k by omega,
            show (1 : ℕ) < k by omega, show (2 : ℕ) < k by omega, show (3 : ℕ) < k by omega,
            show k ≠ 0 by omega]
        · have hval : P12617694577874366909.f1 (k - 2) = (1 : ℤ) := by
            rw [ih2]
            simp [hm, show k - 2 ≠ 0 by omega]
          have hkmod : k % 4 = 0 := by omega
          rw [hstep]
          simp [hval, hf0, hf1, hf2, hf3, hkmod, show k - 2 < k by omega,
            show (1 : ℕ) < k by omega, show (2 : ℕ) < k by omega, show (3 : ℕ) < k by omega,
            show k ≠ 0 by omega]
        · have hval : P12617694577874366909.f1 (k - 2) = (2 : ℤ) := by
            rw [ih2]
            simp [hm, show k - 2 ≠ 0 by omega]
          have hkmod : k % 4 = 1 := by omega
          rw [hstep]
          simp [hval, hf0, hf1, hf2, hf3, hkmod, show k - 2 < k by omega,
            show (1 : ℕ) < k by omega, show (2 : ℕ) < k by omega, show (3 : ℕ) < k by omega,
            show k ≠ 0 by omega]
  have hf4 : P12617694577874366909.f1 4 = 1 := by
    rw [hf 4]
    norm_num
  have hper : ∀ k : ℕ, 1 ≤ k → P12617694577874366909.f1 (k + 4) = P12617694577874366909.f1 k := by
    intro k hk
    rw [hf (k + 4), hf k]
    have hmod : (k + 4) % 4 = k % 4 := by omega
    simp [hmod, show k ≠ 0 by omega, show k + 4 ≠ 0 by omega]
  have hb0 : A047297.P6545727981941344053.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb1 : A047297.P6545727981941344053.a 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb2 : A047297.P6545727981941344053.a 2 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb3 : A047297.P6545727981941344053.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb4 : A047297.P6545727981941344053.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hrecB : ∀ k : ℕ, 5 ≤ k →
      A047297.P6545727981941344053.a k =
        A047297.P6545727981941344053.a (k - 1) +
        A047297.P6545727981941344053.a (k - 4) -
        A047297.P6545727981941344053.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047297.P6545727981941344053.a, h1, h4, h5] using h
  have hmain : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), P12617694577874366909.f1 j) =
        A047297.P6545727981941344053.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm5 : m < 5
      · interval_cases m <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hm5' : 5 ≤ m := by omega
        have hSn : (∑ j ∈ Finset.range (m + 1), P12617694577874366909.f1 j) =
            (∑ j ∈ Finset.range ((m - 1) + 1), P12617694577874366909.f1 j) +
              P12617694577874366909.f1 m := by
          rw [Finset.sum_range_succ]
          have hm1 : (m - 1) + 1 = m := by omega
          rw [hm1]
        have hSdiff : (∑ j ∈ Finset.range ((m - 4) + 1), P12617694577874366909.f1 j) =
            (∑ j ∈ Finset.range ((m - 5) + 1), P12617694577874366909.f1 j) +
              P12617694577874366909.f1 (m - 4) := by
          rw [Finset.sum_range_succ]
          have hm45 : (m - 5) + 1 = m - 4 := by omega
          rw [hm45]
        have hpern : P12617694577874366909.f1 m = P12617694577874366909.f1 (m - 4) := by
          have h := hper (m - 4) (by omega)
          rwa [show m - 4 + 4 = m by omega] at h
        rw [hSn, ih (m - 1) (by omega), hrecB m hm5',
          ← ih (m - 4) (by omega), ← ih (m - 5) (by omega), hSdiff, hpern]
        ring
  have ha_eq : P12617694577874366909.a n =
      ∑ j ∈ Finset.range (n + 1), P12617694577874366909.f1 j := by
    simp only [P12617694577874366909.a, SequenceMachineLib.memo_apply]
  have hRHS : A047297 (n + 1) = A047297.P6545727981941344053.a n := by
    simp [A047297]
  rw [ha_eq, hmain n, hRHS]
