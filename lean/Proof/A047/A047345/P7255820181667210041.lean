import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n+1+n)/7]` -/
theorem A047345.P7255820181667210041.correct : A047345.P7255820181667210041.Spec := by
  show ∀ n, (A047345.P7255820181667210041.a n : ℤ) = A047345 (n + 1)
  intro n
  have hR : A047345 (n + 1) = ⌈(7 * (n : ℚ)) / 2⌉ := by
    simp [A047345, A047345.P6949138983340683766.a]
  have hL : A047345.P7255820181667210041.a n =
      Nat.nth (fun j : ℕ => (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7) 0 := by
    simp only [A047345.P7255820181667210041.a, A047345.P7255820181667210041.f1,
      SequenceMachineLib.memo_apply]
    exact SequenceMachineLib.nth_eq _ _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = ⌈(7 * (n : ℚ)) / 2⌉ := by
    refine ⟨(⌈(7 * (n : ℚ)) / 2⌉).toNat, ?_⟩
    apply Int.toNat_of_nonneg
    have h1 := Int.le_ceil ((7 * (n : ℚ)) / 2)
    have h2 : (0 : ℚ) ≤ (7 * (n : ℚ)) / 2 := by positivity
    have h3 : (0 : ℚ) ≤ (⌈(7 * (n : ℚ)) / 2⌉ : ℚ) := le_trans h2 h1
    exact_mod_cast h3
  have hceil1 : (7 * (n : ℚ)) / 2 ≤ (m : ℚ) := by
    have h := Int.le_ceil ((7 * (n : ℚ)) / 2)
    rw [← hm] at h
    exact_mod_cast h
  have hceil2 : (m : ℚ) < (7 * (n : ℚ)) / 2 + 1 := by
    have h := Int.ceil_lt_add_one ((7 * (n : ℚ)) / 2)
    rw [← hm] at h
    exact_mod_cast h
  have hm1 : 7 * n ≤ 2 * m := by
    have h : ((7 * n : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hm2 : 2 * m < 7 * n + 2 := by
    have h : ((2 * m : ℕ) : ℚ) < ((7 * n + 2 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hp_iff : ∀ j : ℕ, ((n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7) ↔ m ≤ j := by
    intro j
    constructor
    · intro hj
      by_contra hlt
      push_neg at hlt
      have hjnat : 7 * n < 2 * j + 1 := by
        have h : ((7 * n : ℕ) : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by
          push_cast
          linarith
        exact_mod_cast h
      omega
    · intro hjm
      have hnat : 7 * n < 2 * j + 1 := by omega
      have h : ((7 * n : ℕ) : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at h
      linarith
  have hinf : {j : ℕ | (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hmem : (max B m + 1) ∈ {j : ℕ | (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7} := by
      show (n : ℚ) < (((max B m + 1 : ℕ) : ℚ) + 1 + ((max B m + 1 : ℕ) : ℚ)) / 7
      apply (hp_iff _).2
      have hle1 : m ≤ max B m := le_max_right B m
      omega
    have hle : max B m + 1 ≤ B := hB hmem
    have hle2 : B ≤ max B m := le_max_left B m
    omega
  have hpmem := Nat.nth_mem_of_infinite hinf 0
  have hcount := Nat.count_nth_of_infinite hinf 0
  have hge : m ≤ Nat.nth (fun j : ℕ => (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7) 0 :=
    (hp_iff _).1 hpmem
  have hle : Nat.nth (fun j : ℕ => (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7) 0 ≤ m := by
    by_contra hgt
    push_neg at hgt
    have hpos : 0 < Nat.count (fun j : ℕ => (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7)
        (Nat.nth (fun j : ℕ => (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7) 0) := by
      rw [Nat.count_eq_card_filter_range]
      apply Finset.card_pos.mpr
      exact ⟨m, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hgt, (hp_iff m).2 le_rfl⟩⟩
    omega
  have heq : Nat.nth (fun j : ℕ => (n : ℚ) < ((j : ℚ) + 1 + (j : ℚ)) / 7) 0 = m :=
    le_antisymm hle hge
  rw [hL, hR, heq, hm]
