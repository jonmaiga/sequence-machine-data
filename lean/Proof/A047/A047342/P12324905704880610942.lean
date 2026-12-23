import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[sqrt(dr((1-(n+1)²)²))]` -/
theorem A047342.P12324905704880610942.correct : A047342.P12324905704880610942.Spec := by
  intro n
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdr9 : ∀ x : ℤ, 0 < x → 9 ∣ x → SequenceMachineLib.digitalRoot x = 9 := by
    intro x hx hd
    obtain ⟨k, hk⟩ := hd
    have hN : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx.le
    have hm : x.natAbs % 9 = 0 := by omega
    have hpos : 0 < x.natAbs := by omega
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg (show x ≠ 0 by omega)]
    omega
  have hdr1 : ∀ x : ℤ, 0 < x → 9 ∣ x - 1 → SequenceMachineLib.digitalRoot x = 1 := by
    intro x hx hd
    obtain ⟨k, hk⟩ := hd
    have hN : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx.le
    have hm : x.natAbs % 9 = 1 := by omega
    have hpos : 0 < x.natAbs := by omega
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg (show x ≠ 0 by omega)]
    omega
  have hf : ∀ j : ℕ, P12324905704880610942.f1 j =
      if j = 0 then (0 : ℝ) else if j % 3 = 2 then 1 else 3 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [P12324905704880610942.f1, SequenceMachineLib.memo_apply]
      norm_num [SequenceMachineLib.digitalRoot]
    · have hjge : 1 ≤ j := by omega
      have hmge : (2 : ℤ) ≤ (j : ℤ) + 1 := by
        have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hjge
        omega
      have hpow : (2 : ℤ) ^ 2 ≤ ((j : ℤ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hmge 2
      have hb : (1 - (((j : ℤ) + 1) ^ 2)) < 0 := by
        norm_num at hpow
        linarith
      have hxpos : 0 < (1 - (((j : ℤ) + 1) ^ 2)) ^ 2 := by
        have hpos : (0 : ℤ) < (-(1 - (((j : ℤ) + 1) ^ 2))) ^ 2 :=
          pow_pos (by linarith) 2
        have heq : (1 - (((j : ℤ) + 1) ^ 2)) ^ 2 =
            (-(1 - (((j : ℤ) + 1) ^ 2))) ^ 2 := by ring
        rw [heq]
        exact hpos
      by_cases hmod : j % 3 = 2
      · rw [if_neg hj0, if_pos hmod]
        obtain ⟨t, ht⟩ : ∃ t : ℕ, j + 1 = 3 * t := ⟨(j + 1) / 3, by omega⟩
        have hmz : (j : ℤ) + 1 = 3 * (t : ℤ) := by exact_mod_cast ht
        have hdvd : 9 ∣ ((1 - (((j : ℤ) + 1) ^ 2)) ^ 2 - 1) := by
          refine ⟨9 * (t : ℤ) ^ 4 - 2 * (t : ℤ) ^ 2, ?_⟩
          rw [hmz]
          ring
        have hdig : SequenceMachineLib.digitalRoot ((1 - (((j : ℤ) + 1) ^ 2)) ^ 2) = 1 :=
          hdr1 _ hxpos hdvd
        simp only [P12324905704880610942.f1, SequenceMachineLib.memo_apply]
        push_cast
        rw [hdig]
        norm_num
      · rw [if_neg hj0, if_neg hmod]
        have hdvd3 : 3 ∣ (((j : ℤ) + 1) ^ 2 - 1) := by
          have hcases : (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
          rcases hcases with hc | hc
          · obtain ⟨t, ht⟩ : ∃ t : ℕ, j + 1 = 3 * t + 1 := ⟨(j + 1) / 3, by omega⟩
            have hmz : (j : ℤ) + 1 = 3 * (t : ℤ) + 1 := by exact_mod_cast ht
            refine ⟨3 * (t : ℤ) ^ 2 + 2 * (t : ℤ), ?_⟩
            rw [hmz]
            ring
          · obtain ⟨t, ht⟩ : ∃ t : ℕ, j + 1 = 3 * t + 2 := ⟨(j + 1) / 3, by omega⟩
            have hmz : (j : ℤ) + 1 = 3 * (t : ℤ) + 2 := by exact_mod_cast ht
            refine ⟨3 * (t : ℤ) ^ 2 + 4 * (t : ℤ) + 1, ?_⟩
            rw [hmz]
            ring
        obtain ⟨s, hs⟩ := hdvd3
        have hdvd9 : 9 ∣ (1 - (((j : ℤ) + 1) ^ 2)) ^ 2 := by
          refine ⟨s ^ 2, ?_⟩
          have hsq : (1 - (((j : ℤ) + 1) ^ 2)) ^ 2 = (((j : ℤ) + 1) ^ 2 - 1) ^ 2 := by ring
          rw [hsq, hs]
          ring
        have hdig : SequenceMachineLib.digitalRoot ((1 - (((j : ℤ) + 1) ^ 2)) ^ 2) = 9 :=
          hdr9 _ hxpos hdvd9
        simp only [P12324905704880610942.f1, SequenceMachineLib.memo_apply]
        push_cast
        rw [hdig]
        push_cast
        exact hsqrt9
  have hf0 : P12324905704880610942.f1 0 = 0 := by
    rw [hf 0]
    norm_num
  have hf1 : P12324905704880610942.f1 1 = 3 := by
    rw [hf 1]
    norm_num
  have hf2 : P12324905704880610942.f1 2 = 1 := by
    rw [hf 2]
    norm_num
  have hf3 : P12324905704880610942.f1 3 = 3 := by
    rw [hf 3]
    norm_num
  have hb0 : P2366620083164869497.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P2366620083164869497.a] using h
  have hb1 : P2366620083164869497.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P2366620083164869497.a] using h
  have hb2 : P2366620083164869497.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P2366620083164869497.a] using h
  have hb3 : P2366620083164869497.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P2366620083164869497.a] using h
  have hrec : ∀ n : ℕ, 4 ≤ n → P2366620083164869497.a n =
      P2366620083164869497.a (n - 1) + P2366620083164869497.a (n - 3) -
      P2366620083164869497.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp; omega)
    simpa [P2366620083164869497.a, show n - 1 < n by omega, show n - 3 < n by omega,
      show n - 4 < n by omega] using h
  have hstep : ∀ n : ℕ, P12324905704880610942.a (n + 1) =
      P12324905704880610942.a n + P12324905704880610942.f1 (n + 1) := by
    intro n
    simp only [P12324905704880610942.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hS0 : P12324905704880610942.a 0 = 0 := by
    simp [P12324905704880610942.a, hf0]
  have hS1 : P12324905704880610942.a 1 = 3 := by
    have h := hstep 0
    rw [show (0 + 1 : ℕ) = 1 from rfl, hS0, hf1] at h
    norm_num at h
    exact h
  have hS2 : P12324905704880610942.a 2 = 4 := by
    have h := hstep 1
    rw [show (1 + 1 : ℕ) = 2 from rfl, hS1, hf2] at h
    norm_num at h
    exact h
  have hS3 : P12324905704880610942.a 3 = 7 := by
    have h := hstep 2
    rw [show (2 + 1 : ℕ) = 3 from rfl, hS2, hf3] at h
    norm_num at h
    exact h
  have hSrec : ∀ m : ℕ, P12324905704880610942.a (m + 4) =
      P12324905704880610942.a (m + 3) + P12324905704880610942.a (m + 1) -
      P12324905704880610942.a m := by
    intro m
    have e1 := hstep (m + 3)
    have eidx : m + 3 + 1 = m + 4 := by omega
    rw [eidx] at e1
    have e2 := hstep m
    have hfeq : P12324905704880610942.f1 (m + 4) = P12324905704880610942.f1 (m + 1) := by
      have hmod : (m + 4) % 3 = (m + 1) % 3 := by omega
      rw [hf (m + 4), hf (m + 1), hmod]
      simp [show m + 4 ≠ 0 by omega, show m + 1 ≠ 0 by omega]
    linarith [e1, e2, hfeq]
  have key : ∀ n : ℕ, P12324905704880610942.a n = (P2366620083164869497.a n : ℝ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp [hS0, hb0]
      · simp [hS1, hb1]
      · simp [hS2, hb2]
      · simp [hS3, hb3]
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
      have ih3 := ih (m + 3) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hbr : P2366620083164869497.a (m + 4) =
          P2366620083164869497.a (m + 3) + P2366620083164869497.a (m + 1) -
          P2366620083164869497.a m := by
        have h := hrec (m + 4) (by omega)
        rwa [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
          show m + 4 - 4 = m by omega] at h
      have hbrR : (P2366620083164869497.a (m + 4) : ℝ) =
          (P2366620083164869497.a (m + 3) : ℝ) +
          (P2366620083164869497.a (m + 1) : ℝ) -
          (P2366620083164869497.a m : ℝ) := by
        exact_mod_cast hbr
      rw [hSrec m, ih3, ih1, ih0, hbrR]
  have hA : A047342 (n + 1) = P2366620083164869497.a n := by
    simp [A047342]
  rw [hA]
  exact key n
