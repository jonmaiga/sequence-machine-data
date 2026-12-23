import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)²+1]-4` -/
theorem A047356.P1361866195605223512.correct : A047356.P1361866195605223512.Spec := by
  have hf_even : ∀ k : ℕ, P1361866195605223512.f1 (2 * k) = 5 := by
    intro k
    have hg : Nat.gcd 2 (2 * k) = 2 := by
      rw [Nat.gcd_rec]
      have hm : (2 * k) % 2 = 0 := by omega
      rw [hm]
      simp
    simp [P1361866195605223512.f1, hg]
  have hf_odd : ∀ k : ℕ, P1361866195605223512.f1 (2 * k + 1) = 2 := by
    intro k
    have hg : Nat.gcd 2 (2 * k + 1) = 1 := by
      rw [Nat.gcd_rec]
      have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [hm]
      simp
    simp [P1361866195605223512.f1, hg]
  have ha_succ : ∀ n : ℕ, P1361866195605223512.a (n + 1) =
      P1361866195605223512.a n + (P1361866195605223512.f1 (n + 1) : ℤ) := by
    intro n
    simp only [P1361866195605223512.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have hb0 : P11937709800670156664.a 0 = 1 := by
    have hlt : (0 : ℕ) < ([1] : List ℤ).length := by norm_num
    have h := SequenceMachineLib.rec_of_lt ([1] : List ℤ)
      (fun n a => (7 * ((n : ℤ) + 1)) - a (n - 1) - 10) hlt
    simpa [P11937709800670156664.a] using h
  have hb_step : ∀ n : ℕ, 1 ≤ n → P11937709800670156664.a n =
      7 * ((n : ℤ) + 1) - P11937709800670156664.a (n - 1) - 10 := by
    intro n hn
    have hlen : ([1] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1] : List ℤ)
      (fun n a => (7 * ((n : ℤ) + 1)) - a (n - 1) - 10) hlen
    have hlt : n - 1 < n := by omega
    simpa [P11937709800670156664.a, hlt] using h
  have ha_closed : ∀ k : ℕ, P1361866195605223512.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P1361866195605223512.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      have h00 : P1361866195605223512.f1 0 = 5 := by simpa using hf_even 0
      have h11 : P1361866195605223512.f1 1 = 2 := by simpa using hf_odd 0
      constructor
      · simp [P1361866195605223512.a, h00, Finset.sum_range_succ]
      · simp [P1361866195605223512.a, h00, h11, Finset.sum_range_succ]
    | succ k ih =>
      have hev : P1361866195605223512.a (2 * (k + 1)) =
          7 * (((k + 1 : ℕ)) : ℤ) + 1 := by
        have h := ha_succ (2 * k + 1)
        rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring] at h
        rw [hf_even (k + 1), ih.2] at h
        rw [h]
        push_cast
        ring
      have hod : P1361866195605223512.a (2 * (k + 1) + 1) =
          7 * (((k + 1 : ℕ)) : ℤ) + 3 := by
        have h := ha_succ (2 * (k + 1))
        rw [hf_odd (k + 1), hev] at h
        rw [h]
        push_cast
        ring
      exact ⟨hev, hod⟩
  have hb_closed : ∀ k : ℕ, P11937709800670156664.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P11937709800670156664.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · have h1 := hb_step 1 (by norm_num)
        rw [show (1 : ℕ) - 1 = 0 by omega, hb0] at h1
        norm_num at h1
        simpa using h1
    | succ k ih =>
      have hev : P11937709800670156664.a (2 * (k + 1)) =
          7 * (((k + 1 : ℕ)) : ℤ) + 1 := by
        have h := hb_step (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih.2] at h
        rw [h]
        push_cast
        ring
      have hod : P11937709800670156664.a (2 * (k + 1) + 1) =
          7 * (((k + 1 : ℕ)) : ℤ) + 3 := by
        have h := hb_step (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, hev] at h
        rw [h]
        push_cast
        ring
      exact ⟨hev, hod⟩
  intro n
  simp only [A047356, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : n = 2 * k := by
      rw [hk]
      ring
    rw [hk2, (ha_closed k).1, (hb_closed k).1]
  · rw [hk, (ha_closed k).2, (hb_closed k).2]
