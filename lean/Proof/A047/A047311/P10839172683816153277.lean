import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `4*∑[char[3*n]]+n` -/
theorem A047311.P10839172683816153277.correct : A047311.P10839172683816153277.Spec := by
  intro n
  have hf2 : ∀ k, P10839172683816153277.f2 k = 3 * k := by
    intro k
    simp only [P10839172683816153277.f2, SequenceMachineLib.memo_apply]
  have hf1 : ∀ k, P10839172683816153277.f1 k = if k % 3 = 0 then 1 else 0 := by
    intro k
    by_cases hk : k % 3 = 0
    · have hex : ∃ j, P10839172683816153277.f2 j = k := by
        refine ⟨k / 3, ?_⟩
        rw [hf2]
        omega
      simp only [P10839172683816153277.f1, SequenceMachineLib.memo_apply]
      simp [hex, hk]
    · have hnex : ¬ ∃ j, P10839172683816153277.f2 j = k := by
        rintro ⟨j, hj⟩
        rw [hf2 j] at hj
        omega
      simp only [P10839172683816153277.f1, SequenceMachineLib.memo_apply]
      simp [hnex, hk]
  have ha_succ : ∀ n, P10839172683816153277.a (n + 1) =
      P10839172683816153277.a n + 4 * P10839172683816153277.f1 (n + 1) + 1 := by
    intro n
    simp only [P10839172683816153277.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have ha_succZ : ∀ n, (P10839172683816153277.a (n + 1) : ℤ) =
      (P10839172683816153277.a n : ℤ) + 4 * (P10839172683816153277.f1 (n + 1) : ℤ) + 1 := by
    intro n
    exact_mod_cast ha_succ n
  have hf10 : P10839172683816153277.f1 0 = 1 := by simp [hf1]
  have hf11 : P10839172683816153277.f1 1 = 0 := by simp [hf1]
  have hf12 : P10839172683816153277.f1 2 = 0 := by simp [hf1]
  have hf13 : P10839172683816153277.f1 3 = 1 := by simp [hf1]
  have ha0 : P10839172683816153277.a 0 = 4 := by
    simp only [P10839172683816153277.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hf10]
  have ha1 : P10839172683816153277.a 1 = 5 := by
    calc P10839172683816153277.a 1 =
          P10839172683816153277.a 0 + 4 * P10839172683816153277.f1 1 + 1 := ha_succ 0
      _ = 5 := by rw [ha0, hf11]
  have ha2 : P10839172683816153277.a 2 = 6 := by
    calc P10839172683816153277.a 2 =
          P10839172683816153277.a 1 + 4 * P10839172683816153277.f1 2 + 1 := ha_succ 1
      _ = 6 := by rw [ha1, hf12]
  have ha3 : P10839172683816153277.a 3 = 11 := by
    calc P10839172683816153277.a 3 =
          P10839172683816153277.a 2 + 4 * P10839172683816153277.f1 3 + 1 := ha_succ 2
      _ = 11 := by rw [ha2, hf13]
  have hA0 : (P10839172683816153277.a 0 : ℤ) = 4 := by exact_mod_cast ha0
  have hA1 : (P10839172683816153277.a 1 : ℤ) = 5 := by exact_mod_cast ha1
  have hA2 : (P10839172683816153277.a 2 : ℤ) = 6 := by exact_mod_cast ha2
  have hA3 : (P10839172683816153277.a 3 : ℤ) = 11 := by exact_mod_cast ha3
  have hB0 : A047311.P14346593823484831739.a 0 = 4 := by
    have hlt : (0 : ℕ) < ([4, 5, 6, 11] : List ℤ).length := by decide
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hB1 : A047311.P14346593823484831739.a 1 = 5 := by
    have hlt : (1 : ℕ) < ([4, 5, 6, 11] : List ℤ).length := by decide
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hB2 : A047311.P14346593823484831739.a 2 = 6 := by
    have hlt : (2 : ℕ) < ([4, 5, 6, 11] : List ℤ).length := by decide
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hB3 : A047311.P14346593823484831739.a 3 = 11 := by
    have hlt : (3 : ℕ) < ([4, 5, 6, 11] : List ℤ).length := by decide
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hBstep : ∀ t, A047311.P14346593823484831739.a (t + 4) =
      A047311.P14346593823484831739.a (t + 3) +
      A047311.P14346593823484831739.a (t + 1) -
      A047311.P14346593823484831739.a t := by
    intro t
    have hlen : ([4, 5, 6, 11] : List ℤ).length ≤ t + 4 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h1 : t + 3 < t + 4 := by omega
    have h2 : t + 1 < t + 4 := by omega
    have h3 : t < t + 4 := by omega
    have hs1 : t + 4 - 1 = t + 3 := by omega
    have hs2 : t + 4 - 3 = t + 1 := by omega
    have hs3 : t + 4 - 4 = t := by omega
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h2, h3, hs1, hs2, hs3]
  have hfper : ∀ t, P10839172683816153277.f1 (t + 4) = P10839172683816153277.f1 (t + 1) := by
    intro t
    rw [hf1 (t + 4), hf1 (t + 1)]
    have hmod : (t + 4) % 3 = (t + 1) % 3 := by omega
    rw [hmod]
  have hAstep : ∀ t, (P10839172683816153277.a (t + 4) : ℤ) =
      (P10839172683816153277.a (t + 3) : ℤ) + (P10839172683816153277.a (t + 1) : ℤ) -
      (P10839172683816153277.a t : ℤ) := by
    intro t
    have h1 : (P10839172683816153277.a (t + 4) : ℤ) =
        (P10839172683816153277.a (t + 3) : ℤ) + 4 * (P10839172683816153277.f1 (t + 4) : ℤ) + 1 :=
      ha_succZ (t + 3)
    have h2 : (P10839172683816153277.a (t + 1) : ℤ) =
        (P10839172683816153277.a t : ℤ) + 4 * (P10839172683816153277.f1 (t + 1) : ℤ) + 1 :=
      ha_succZ t
    have hp : (P10839172683816153277.f1 (t + 4) : ℤ) = (P10839172683816153277.f1 (t + 1) : ℤ) := by
      exact_mod_cast hfper t
    linarith
  have hmain : ∀ n, (P10839172683816153277.a n : ℤ) =
      A047311.P14346593823484831739.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hA0, hB0]
        · rw [hA1, hB1]
        · rw [hA2, hB2]
        · rw [hA3, hB3]
      · obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
        rw [hAstep t, hBstep t, IH (t + 3) (by omega), IH (t + 1) (by omega), IH t (by omega)]
  rw [hmain n]
  simp [A047311]
