import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(∑[n]-1)%2+1]` -/
theorem A047237.P12172321120559164115.correct : A047237.P12172321120559164115.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P12172321120559164115.f2 j = j := by
    intro j
    simp only [P12172321120559164115.f2, SequenceMachineLib.memo_apply]
  have hsum_succ : ∀ t : ℕ,
      (∑ j ∈ Finset.range (t + 1 + 1), P12172321120559164115.f2 j) =
        (∑ j ∈ Finset.range (t + 1), P12172321120559164115.f2 j) +
          P12172321120559164115.f2 (t + 1) := by
    intro t
    exact Finset.sum_range_succ _ _
  have hsum_add4 : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 4 + 1), P12172321120559164115.f2 j) =
        (∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) + (4 * m + 10) := by
    intro m
    calc (∑ j ∈ Finset.range (m + 4 + 1), P12172321120559164115.f2 j)
        = (∑ j ∈ Finset.range (m + 3 + 1), P12172321120559164115.f2 j) +
            P12172321120559164115.f2 (m + 4) := hsum_succ (m + 3)
      _ = ((∑ j ∈ Finset.range (m + 2 + 1), P12172321120559164115.f2 j) +
            P12172321120559164115.f2 (m + 3)) + P12172321120559164115.f2 (m + 4) :=
          congrArg (fun x => x + P12172321120559164115.f2 (m + 4)) (hsum_succ (m + 2))
      _ = (((∑ j ∈ Finset.range (m + 1 + 1), P12172321120559164115.f2 j) +
            P12172321120559164115.f2 (m + 2)) + P12172321120559164115.f2 (m + 3)) +
              P12172321120559164115.f2 (m + 4) :=
          congrArg (fun x => (x + P12172321120559164115.f2 (m + 3)) +
            P12172321120559164115.f2 (m + 4)) (hsum_succ (m + 1))
      _ = ((((∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) +
            P12172321120559164115.f2 (m + 1)) + P12172321120559164115.f2 (m + 2)) +
              P12172321120559164115.f2 (m + 3)) + P12172321120559164115.f2 (m + 4) :=
          congrArg (fun x => ((x + P12172321120559164115.f2 (m + 2)) +
            P12172321120559164115.f2 (m + 3)) + P12172321120559164115.f2 (m + 4))
            (hsum_succ m)
      _ = (∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) + (4 * m + 10) := by
          rw [hf2 (m + 1), hf2 (m + 2), hf2 (m + 3), hf2 (m + 4)]
          ring
  have hsum_pos : ∀ m : ℕ, 1 ≤ ∑ j ∈ Finset.range (m + 1 + 1), P12172321120559164115.f2 j := by
    intro m
    induction m with
    | zero =>
      simp [Finset.sum_range_succ, hf2]
    | succ k ih =>
      rw [hsum_succ (k + 1)]
      omega
  have htmod_nat : ∀ k : ℕ, Int.tmod ((k : ℤ)) 2 = (((k % 2 : ℕ) : ℤ)) := fun k => rfl
  have hperiod : ∀ m : ℕ, 1 ≤ m →
      P12172321120559164115.f1 (m + 4) = P12172321120559164115.f1 m := by
    intro m hm
    have hmpos : 1 ≤ ∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j := by
      have h := hsum_pos (m - 1)
      rwa [show m - 1 + 1 = m by omega] at h
    have hS := hsum_add4 m
    have e1 : (((∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j : ℕ) : ℤ) - 1) =
        (((∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) - 1 : ℕ) : ℤ) := by
      omega
    have e2 : (((∑ j ∈ Finset.range (m + 4 + 1), P12172321120559164115.f2 j : ℕ) : ℤ) - 1) =
        ((((∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) - 1) +
          (4 * m + 10) : ℕ) : ℤ) := by
      omega
    have hmod : ((∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) - 1 +
        (4 * m + 10)) % 2 =
        ((∑ j ∈ Finset.range (m + 1), P12172321120559164115.f2 j) - 1) % 2 := by
      omega
    simp only [P12172321120559164115.f1, SequenceMachineLib.memo_apply]
    rw [e2, e1, htmod_nat, htmod_nat, hmod]
  have hf_block : ∀ k : ℕ,
      P12172321120559164115.f1 (4 * k + 1) = 1 ∧
      P12172321120559164115.f1 (4 * k + 2) = 1 ∧
      P12172321120559164115.f1 (4 * k + 3) = 2 ∧
      P12172321120559164115.f1 (4 * k + 4) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rfl, by rfl, by rfl, by rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, hperiod (4 * k + 1) (by omega), ih1]
      · rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by ring, hperiod (4 * k + 2) (by omega), ih2]
      · rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring, hperiod (4 * k + 3) (by omega), ih3]
      · rw [show 4 * (k + 1) + 4 = (4 * k + 4) + 4 by ring, hperiod (4 * k + 4) (by omega), ih4]
  have ha_eq : ∀ m : ℕ,
      P12172321120559164115.a m = ∑ j ∈ Finset.range (m + 1), P12172321120559164115.f1 j := by
    intro m
    simp only [P12172321120559164115.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ m : ℕ,
      P12172321120559164115.a (m + 1) =
        P12172321120559164115.a m + P12172321120559164115.f1 (m + 1) := by
    intro m
    rw [ha_eq (m + 1), Finset.sum_range_succ, ← ha_eq m]
  have ha_block : ∀ k : ℕ,
      P12172321120559164115.a (4 * k) = 6 * (k : ℤ) ∧
      P12172321120559164115.a (4 * k + 1) = 6 * (k : ℤ) + 1 ∧
      P12172321120559164115.a (4 * k + 2) = 6 * (k : ℤ) + 2 ∧
      P12172321120559164115.a (4 * k + 3) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rfl, by rfl, by rfl, by rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have h0 : P12172321120559164115.a (4 * (k + 1)) = 6 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 4 * (k + 1) = 4 * k + 3 + 1 by ring, ha_succ (4 * k + 3),
          show 4 * k + 3 + 1 = 4 * k + 4 by ring, ih4, (hf_block k).2.2.2]
        push_cast
        ring
      have h1 : P12172321120559164115.a (4 * (k + 1) + 1) = 6 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [ha_succ (4 * (k + 1)), h0, (hf_block (k + 1)).1]
      have h2 : P12172321120559164115.a (4 * (k + 1) + 2) = 6 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [show 4 * (k + 1) + 2 = (4 * (k + 1) + 1) + 1 by ring,
          ha_succ (4 * (k + 1) + 1), h1, (hf_block (k + 1)).2.1]
        push_cast
        ring
      have h3 : P12172321120559164115.a (4 * (k + 1) + 3) = 6 * ((k + 1 : ℕ) : ℤ) + 4 := by
        rw [show 4 * (k + 1) + 3 = (4 * (k + 1) + 2) + 1 by ring,
          ha_succ (4 * (k + 1) + 2), h2, (hf_block (k + 1)).2.2.1]
        push_cast
        ring
      exact ⟨h0, h1, h2, h3⟩
  have hb4 : ∀ m : ℕ,
      P11499323888522605392.a (m + 4) = P11499323888522605392.a m + 6 := by
    intro m
    have hlen : [0, 1, 2, 4].length ≤ m + 4 := by
      have hl : [0, 1, 2, 4].length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le [0, 1, 2, 4]
      (fun n a => a (n - 4) + 6) (n := m + 4) hlen
    have hsub : m + 4 - 4 = m := by omega
    have hlt : m < m + 4 := by omega
    simp only [P11499323888522605392.a]
    rw [h]
    simp only [hsub, if_pos hlt]
  have hb_init :
      P11499323888522605392.a 0 = 0 ∧ P11499323888522605392.a 1 = 1 ∧
      P11499323888522605392.a 2 = 2 ∧ P11499323888522605392.a 3 = 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [P11499323888522605392.a] using
        SequenceMachineLib.rec_of_lt [0, 1, 2, 4] (fun n a => a (n - 4) + 6)
          (n := 0) (by decide)
    · simpa [P11499323888522605392.a] using
        SequenceMachineLib.rec_of_lt [0, 1, 2, 4] (fun n a => a (n - 4) + 6)
          (n := 1) (by decide)
    · simpa [P11499323888522605392.a] using
        SequenceMachineLib.rec_of_lt [0, 1, 2, 4] (fun n a => a (n - 4) + 6)
          (n := 2) (by decide)
    · simpa [P11499323888522605392.a] using
        SequenceMachineLib.rec_of_lt [0, 1, 2, 4] (fun n a => a (n - 4) + 6)
          (n := 3) (by decide)
  have hb_block : ∀ k : ℕ,
      P11499323888522605392.a (4 * k) = 6 * k ∧
      P11499323888522605392.a (4 * k + 1) = 6 * k + 1 ∧
      P11499323888522605392.a (4 * k + 2) = 6 * k + 2 ∧
      P11499323888522605392.a (4 * k + 3) = 6 * k + 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hb_init.1
      · simpa using hb_init.2.1
      · simpa using hb_init.2.2.1
      · simpa using hb_init.2.2.2
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have h0 : P11499323888522605392.a (4 * (k + 1)) = 6 * (k + 1) := by
        rw [show 4 * (k + 1) = 4 * k + 4 by ring, hb4 (4 * k), ih1]
        ring
      have h1 : P11499323888522605392.a (4 * (k + 1) + 1) = 6 * (k + 1) + 1 := by
        rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, hb4 (4 * k + 1), ih2]
        ring
      have h2 : P11499323888522605392.a (4 * (k + 1) + 2) = 6 * (k + 1) + 2 := by
        rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by ring, hb4 (4 * k + 2), ih3]
        ring
      have h3 : P11499323888522605392.a (4 * (k + 1) + 3) = 6 * (k + 1) + 4 := by
        rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring, hb4 (4 * k + 3), ih4]
        ring
      exact ⟨h0, h1, h2, h3⟩
  have hRHS : A047237 (n + 1) =
      ((P11499323888522605392.a n : ℕ) : ℤ) := by
    simp [A047237]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
  · have hna := (ha_block (n / 4)).1
    have hnb := (hb_block (n / 4)).1
    rw [show 4 * (n / 4) = n by omega] at hna hnb
    rw [hna, hRHS, hnb]
    push_cast
    ring
  · have hna := (ha_block (n / 4)).2.1
    have hnb := (hb_block (n / 4)).2.1
    rw [show 4 * (n / 4) + 1 = n by omega] at hna hnb
    rw [hna, hRHS, hnb]
    push_cast
    ring
  · have hna := (ha_block (n / 4)).2.2.1
    have hnb := (hb_block (n / 4)).2.2.1
    rw [show 4 * (n / 4) + 2 = n by omega] at hna hnb
    rw [hna, hRHS, hnb]
    push_cast
    ring
  · have hna := (ha_block (n / 4)).2.2.2
    have hnb := (hb_block (n / 4)).2.2.2
    rw [show 4 * (n / 4) + 3 = n by omega] at hna hnb
    rw [hna, hRHS, hnb]
    push_cast
    ring
