import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^and(3, a(n-1))]` with `a(0)=1, a(1)=1` -/
theorem A047350.P3124897617548075813.correct : A047350.P3124897617548075813.Spec := by
  unfold P3124897617548075813.Spec
  intro n
  have hf0 : P3124897617548075813.f1 0 = 1 := by
    simp [P3124897617548075813.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : P3124897617548075813.f1 1 = 1 := by
    simp [P3124897617548075813.f1, SequenceMachineLib.rec_of_lt]
  have hf_step : ∀ k, 2 ≤ k →
      P3124897617548075813.f1 k = 2 ^ Nat.land 3 (P3124897617548075813.f1 (k - 1)) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [1, 1]
      (fun n f1 => 2 ^ Nat.land 3 (f1 (n - 1))) (n := k) (by simpa using hk)
    have hlt : k - 1 < k := by omega
    simpa [P3124897617548075813.f1, hlt] using h
  have hF : ∀ j, (j % 3 = 0 → j ≠ 0 → P3124897617548075813.f1 j = 4) ∧
      (j % 3 = 1 → P3124897617548075813.f1 j = 1) ∧
      (j % 3 = 2 → P3124897617548075813.f1 j = 2) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 2
      · interval_cases j
        · refine ⟨?_, ?_, ?_⟩
          · intro _ hne
            exact (hne rfl).elim
          · intro hm
            exfalso
            norm_num at hm
          · intro hm
            exfalso
            norm_num at hm
        · refine ⟨?_, ?_, ?_⟩
          · intro hm _
            exfalso
            norm_num at hm
          · intro _
            exact hf1
          · intro hm
            exfalso
            norm_num at hm
      · have hj2 : 2 ≤ j := by omega
        have hprev := ih (j - 1) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro hm0 _
          have hmprev : (j - 1) % 3 = 2 := by omega
          have hval := hprev.2.2 hmprev
          rw [hf_step j hj2, hval]
          decide
        · intro hm1
          have hmprev : (j - 1) % 3 = 0 := by omega
          have hne : j - 1 ≠ 0 := by omega
          have hval := hprev.1 hmprev hne
          rw [hf_step j hj2, hval]
          decide
        · intro hm2
          have hmprev : (j - 1) % 3 = 1 := by omega
          have hval := hprev.2.1 hmprev
          rw [hf_step j hj2, hval]
          decide
  have hF0 : ∀ j, j % 3 = 0 → j ≠ 0 → P3124897617548075813.f1 j = 4 :=
    fun j hj hne => (hF j).1 hj hne
  have hF1 : ∀ j, j % 3 = 1 → P3124897617548075813.f1 j = 1 :=
    fun j hj => (hF j).2.1 hj
  have hF2 : ∀ j, j % 3 = 2 → P3124897617548075813.f1 j = 2 :=
    fun j hj => (hF j).2.2 hj
  have hb0 : P10128043703620444739.a 0 = 1 := by
    simp [P10128043703620444739.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P10128043703620444739.a 1 = 2 := by
    simp [P10128043703620444739.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P10128043703620444739.a 2 = 4 := by
    simp [P10128043703620444739.a, SequenceMachineLib.rec_of_lt]
  have hb_step : ∀ k, 3 ≤ k →
      P10128043703620444739.a k = P10128043703620444739.a (k - 3) + 7 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [1, 2, 4]
      (fun n a => a (n - 3) + 7) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P10128043703620444739.a, hlt] using h
  have ha_eq : ∀ k, P3124897617548075813.a k =
      ∑ j ∈ Finset.range (k + 1), P3124897617548075813.f1 j := by
    intro k
    simp [P3124897617548075813.a]
  have ha_succ : ∀ k, P3124897617548075813.a (k + 1) =
      P3124897617548075813.a k + P3124897617548075813.f1 (k + 1) := by
    intro k
    rw [ha_eq (k + 1), ha_eq k, Finset.sum_range_succ]
  have hmain : ∀ k, P3124897617548075813.a k = P10128043703620444739.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · rw [ha_eq 0, hb0]
          simp [hf0]
        · rw [ha_eq 1, hb1]
          simp [Finset.sum_range_succ, hf0, hf1]
        · have hv2 : P3124897617548075813.f1 2 = 2 := hF2 2 (by decide)
          rw [ha_eq 2, hb2]
          simp [Finset.sum_range_succ, hf0, hf1, hv2]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        have ih_m := ih m (by omega)
        have hB : P10128043703620444739.a (m + 3) =
            P10128043703620444739.a m + 7 := by
          have h := hb_step (m + 3) (by omega)
          simpa using h
        have hA_expand : P3124897617548075813.a (m + 3) =
            P3124897617548075813.a m +
              (P3124897617548075813.f1 (m + 1) + P3124897617548075813.f1 (m + 2) +
                P3124897617548075813.f1 (m + 3)) := by
          have e3 : P3124897617548075813.a (m + 3) =
              P3124897617548075813.a (m + 2) + P3124897617548075813.f1 (m + 3) :=
            ha_succ (m + 2)
          have e2 : P3124897617548075813.a (m + 2) =
              P3124897617548075813.a (m + 1) + P3124897617548075813.f1 (m + 2) :=
            ha_succ (m + 1)
          have e1 : P3124897617548075813.a (m + 1) =
              P3124897617548075813.a m + P3124897617548075813.f1 (m + 1) :=
            ha_succ m
          rw [e3, e2, e1]
          ring
        have htriple : P3124897617548075813.f1 (m + 1) +
            P3124897617548075813.f1 (m + 2) + P3124897617548075813.f1 (m + 3) = 7 := by
          have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hmod with hm | hm | hm
          · have a1 : P3124897617548075813.f1 (m + 1) = 1 := hF1 _ (by omega)
            have a2 : P3124897617548075813.f1 (m + 2) = 2 := hF2 _ (by omega)
            have a3 : P3124897617548075813.f1 (m + 3) = 4 := hF0 _ (by omega) (by omega)
            rw [a1, a2, a3]
          · have a1 : P3124897617548075813.f1 (m + 1) = 2 := hF2 _ (by omega)
            have a2 : P3124897617548075813.f1 (m + 2) = 4 := hF0 _ (by omega) (by omega)
            have a3 : P3124897617548075813.f1 (m + 3) = 1 := hF1 _ (by omega)
            rw [a1, a2, a3]
          · have a1 : P3124897617548075813.f1 (m + 1) = 4 := hF0 _ (by omega) (by omega)
            have a2 : P3124897617548075813.f1 (m + 2) = 1 := hF1 _ (by omega)
            have a3 : P3124897617548075813.f1 (m + 3) = 2 := hF2 _ (by omega)
            rw [a1, a2, a3]
        rw [hA_expand, htriple, ih_m, hB]
  rw [hmain n]
  simp [A047350]
