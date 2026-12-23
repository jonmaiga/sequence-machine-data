import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(∑[n+2]-3)%3+1]` -/
theorem A047342.P8878247703030835676.correct : A047342.P8878247703030835676.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P8878247703030835676.f2 j = j + 2 := by
    intro j
    simp only [P8878247703030835676.f2, SequenceMachineLib.memo_apply]
  have ha_eq : ∀ m : ℕ, P8878247703030835676.a m =
      ∑ j ∈ Finset.range (m + 1), P8878247703030835676.f1 j := by
    intro m
    simp only [P8878247703030835676.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ m : ℕ, P8878247703030835676.a (m + 1) =
      P8878247703030835676.a m + P8878247703030835676.f1 (m + 1) := by
    intro m
    rw [ha_eq (m + 1), Finset.sum_range_succ, ← ha_eq m]
  have hS_succ : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1 + 1), P8878247703030835676.f2 j) =
        (∑ j ∈ Finset.range (k + 1), P8878247703030835676.f2 j) + (k + 3) := by
    intro k
    rw [Finset.sum_range_succ, hf2 (k + 1)]
  have hSmod : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), P8878247703030835676.f2 j) % 3 =
        if k % 3 = 2 then 0 else 2 := by
    intro k
    induction k with
    | zero => simp [hf2]
    | succ k ih =>
      rw [hS_succ k]
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hm | hm | hm
      · have e1 : ¬ k % 3 = 2 := by omega
        have e2 : ¬ (k + 1) % 3 = 2 := by omega
        rw [if_neg e1] at ih
        rw [if_neg e2]
        omega
      · have e1 : ¬ k % 3 = 2 := by omega
        have e2 : (k + 1) % 3 = 2 := by omega
        rw [if_neg e1] at ih
        rw [if_pos e2]
        omega
      · have e1 : k % 3 = 2 := hm
        have e2 : ¬ (k + 1) % 3 = 2 := by omega
        rw [if_pos e1] at ih
        rw [if_neg e2]
        omega
  have hf1f : ∀ m : ℕ, 1 ≤ m →
      P8878247703030835676.f1 m = if m % 3 = 2 then 1 else 3 := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hge : 3 ≤ ∑ j ∈ Finset.range (k + 1 + 1), P8878247703030835676.f2 j := by
      have h := hS_succ k
      omega
    have hcast : (((∑ j ∈ Finset.range (k + 1 + 1),
          P8878247703030835676.f2 j : ℕ) : ℤ) - 3) =
        ((((∑ j ∈ Finset.range (k + 1 + 1), P8878247703030835676.f2 j) - 3 : ℕ) : ℤ)) := by
      omega
    have hmodnat : ((∑ j ∈ Finset.range (k + 1 + 1), P8878247703030835676.f2 j) - 3) % 3 =
        (∑ j ∈ Finset.range (k + 1 + 1), P8878247703030835676.f2 j) % 3 := by
      omega
    have htmod : Int.tmod ((((∑ j ∈ Finset.range (k + 1 + 1),
          P8878247703030835676.f2 j) - 3 : ℕ) : ℤ)) 3 =
        (((((∑ j ∈ Finset.range (k + 1 + 1), P8878247703030835676.f2 j) - 3 : ℕ) % 3 : ℕ) : ℤ)) := rfl
    simp only [P8878247703030835676.f1, SequenceMachineLib.memo_apply, hcast]
    rw [htmod, hmodnat, hSmod (k + 1)]
    by_cases h : (k + 1) % 3 = 2 <;> simp [h]
  have hf0 : P8878247703030835676.f1 0 = 0 := by
    have hS0 : (∑ j ∈ Finset.range (0 + 1), P8878247703030835676.f2 j) = 2 := by
      simp [hf2]
    simp only [P8878247703030835676.f1, SequenceMachineLib.memo_apply, hS0]
    decide
  have hf_1 : P8878247703030835676.f1 1 = 3 := by
    simpa using hf1f 1 (by norm_num)
  have hf_2 : P8878247703030835676.f1 2 = 1 := by
    simpa using hf1f 2 (by norm_num)
  have hf_3 : P8878247703030835676.f1 3 = 3 := by
    simpa using hf1f 3 (by norm_num)
  have ha0 : P8878247703030835676.a 0 = 0 := by
    rw [ha_eq 0]
    simp [hf0]
  have ha1 : P8878247703030835676.a 1 = 3 := by
    have h : P8878247703030835676.a 1 =
        P8878247703030835676.a 0 + P8878247703030835676.f1 1 := ha_succ 0
    rw [ha0, hf_1] at h
    simpa using h
  have ha2 : P8878247703030835676.a 2 = 4 := by
    have h : P8878247703030835676.a 2 =
        P8878247703030835676.a 1 + P8878247703030835676.f1 2 := ha_succ 1
    rw [ha1, hf_2] at h
    simpa using h
  have ha3 : P8878247703030835676.a 3 = 7 := by
    have h : P8878247703030835676.a 3 =
        P8878247703030835676.a 2 + P8878247703030835676.f1 3 := ha_succ 2
    rw [ha2, hf_3] at h
    simpa using h
  have ha_rec : ∀ k : ℕ, P8878247703030835676.a (k + 4) =
      P8878247703030835676.a (k + 3) + P8878247703030835676.a (k + 1) -
        P8878247703030835676.a k := by
    intro k
    have hfreq : P8878247703030835676.f1 (k + 4) = P8878247703030835676.f1 (k + 1) := by
      rw [hf1f (k + 4) (by omega), hf1f (k + 1) (by omega)]
      by_cases h : (k + 1) % 3 = 2
      · have h4 : (k + 4) % 3 = 2 := by omega
        simp [h, h4]
      · have h4 : ¬ (k + 4) % 3 = 2 := by omega
        simp [h, h4]
    have h4 : P8878247703030835676.a (k + 4) =
        P8878247703030835676.a (k + 3) + P8878247703030835676.f1 (k + 4) :=
      ha_succ (k + 3)
    have h1 : P8878247703030835676.a (k + 1) =
        P8878247703030835676.a k + P8878247703030835676.f1 (k + 1) :=
      ha_succ k
    omega
  have hb0 : A047342.P2366620083164869497.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 3, 4, 7] : List ℤ).length by decide)
    simp only [A047342.P2366620083164869497.a]
    rw [h]
    decide
  have hb1 : A047342.P2366620083164869497.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 3, 4, 7] : List ℤ).length by decide)
    simp only [A047342.P2366620083164869497.a]
    rw [h]
    decide
  have hb2 : A047342.P2366620083164869497.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 3, 4, 7] : List ℤ).length by decide)
    simp only [A047342.P2366620083164869497.a]
    rw [h]
    decide
  have hb3 : A047342.P2366620083164869497.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 3, 4, 7] : List ℤ).length by decide)
    simp only [A047342.P2366620083164869497.a]
    rw [h]
    decide
  have hb_rec : ∀ k : ℕ, A047342.P2366620083164869497.a (k + 4) =
      A047342.P2366620083164869497.a (k + 3) +
        A047342.P2366620083164869497.a (k + 1) -
        A047342.P2366620083164869497.a k := by
    intro k
    have hlen : ([0, 3, 4, 7] : List ℤ).length ≤ k + 4 := by
      have hl : ([0, 3, 4, 7] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [A047342.P2366620083164869497.a, h]
    rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega,
      if_pos (show k + 3 < k + 4 by omega),
      if_pos (show k + 1 < k + 4 by omega),
      if_pos (show k < k + 4 by omega)]
  have key : ∀ k : ℕ, P8878247703030835676.a k =
      A047342.P2366620083164869497.a k := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      rw [ha_rec m, hb_rec m, ih (m + 3) (by omega), ih (m + 1) (by omega),
        ih m (by omega)]
  rw [key n]
  simp only [A047342, Nat.add_sub_cancel]
