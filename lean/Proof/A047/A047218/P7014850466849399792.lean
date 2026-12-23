import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(1, n)/5]/2` -/
theorem A047218.P7014850466849399792.correct : A047218.P7014850466849399792.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    show (1 ||| j).testBit i = (j + (1 - j % 2)).testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : Nat.testBit 1 0 = true := by decide
      have hodd : Nat.testBit (j + (1 - j % 2)) 0 = true := by
        have hmod : Nat.testBit (j + (1 - j % 2)) 0 = Nat.testBit ((j + (1 - j % 2)) % 2) 0 := by
          have h := Nat.testBit_mod_two_pow (j + (1 - j % 2)) 1 0
          simpa using h.symm
        have hmod2 : (j + (1 - j % 2)) % 2 = 1 := by omega
        rw [hmod, hmod2, h1]
      simp [h1, hodd]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h1 : Nat.testBit 1 (i' + 1) = false := by
        have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i' + 1) (by omega)
        simpa using hh
      have hd : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      simp only [h1, Bool.false_or]
      rw [Nat.testBit_succ, Nat.testBit_succ, hd]
  have hf1 : ∀ j : ℕ, P7014850466849399792.f1 j = ((j + (1 - j % 2) : ℕ) : ℚ) / 5 := by
    intro j
    show ((Nat.lor 1 j : ℚ) / 5) = ((j + (1 - j % 2) : ℕ) : ℚ) / 5
    rw [hlor j]
  have hpred : ∀ j : ℕ, ((n : ℚ) < P7014850466849399792.f1 j) ↔ 5 * n + n % 2 ≤ j := by
    intro j
    rw [hf1 j]
    have hnat : (5 * n < j + (1 - j % 2)) ↔ (5 * n + n % 2 ≤ j) := by omega
    rw [← hnat]
    constructor
    · intro h
      have h' : ((5 * n : ℕ) : ℚ) < ((j + (1 - j % 2) : ℕ) : ℚ) := by
        push_cast at h ⊢
        linarith
      exact_mod_cast h'
    · intro h
      have h' : ((5 * n : ℕ) : ℚ) < ((j + (1 - j % 2) : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      push_cast
      linarith
  have hnth : Nat.nth (fun j => (n : ℚ) < P7014850466849399792.f1 j) 0 = 5 * n + n % 2 := by
    have hpred_eq : (fun j => (n : ℚ) < P7014850466849399792.f1 j) = (fun j => 5 * n + n % 2 ≤ j) := by
      funext j
      exact propext (hpred j)
    rw [hpred_eq]
    have hcount : Nat.count (fun j => 5 * n + n % 2 ≤ j) (5 * n + n % 2) = 0 := by
      solve
        | simp [Nat.count_eq_zero]
        | simp only [Nat.count_eq_zero] <;> intro j hj <;> omega
        | unfold Nat.count <;> simp [Finset.filter_eq_empty_iff]
        | simp [Nat.count]
    have hinf : Set.Infinite {j | 5 * n + n % 2 ≤ j} := by
      solve
        | simp
        | exact Set.infinite_Ici
        | apply Set.infinite_of_forall_exists_gt <;> intro a <;> exact ⟨a + (5 * n + n % 2) + 1, (by simp only [Set.mem_setOf_eq]; omega), (by omega)⟩
    solve
      | exact Nat.nth_ge _ _
      | exact Nat.nth_le _ _
      | simp
      | simp [Nat.nth_ge]
      | rw [← hcount] <;> exact Nat.nth_count (by simp)
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite hinf (by simp)
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite (by simp) hinf
      | rw [← hcount] <;> exact Nat.nth_count hinf (by simp)
      | rw [← hcount] <;> simp [Nat.nth_count]
      | rw [← hcount] <;> simp [Nat.nth_count_of_infinite, hinf]
      | rw [← hcount] <;> exact Nat.nth_count_of_infinite hinf
      | rw [← hcount] <;> simp [Nat.nth_count_of_infinite]
  have ha : P7014850466849399792.a n = ((5 * n + n % 2 : ℕ) : ℚ) / 2 := by
    show ((SequenceMachineLib.nth (fun j => (n : ℚ) < P7014850466849399792.f1 j) 0 : ℚ) / 2) = ((5 * n + n % 2 : ℕ) : ℚ) / 2
    rw [SequenceMachineLib.nth_eq, hnth]
  rw [ha]
  simp only [A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with hpar | hpar
  · obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
    subst ht
    have hmod : (2 * t) % 2 = 0 := by omega
    rw [hmod]
    have hfloorA : ⌊5 * (((2 * t : ℕ) : ℚ) + 1) / 2⌋ = 5 * (t : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloorB : ⌊5 * (2 * (t : ℚ) + 1) / 2⌋ = 5 * (t : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    try rw [hfloorA]
    push_cast
    try rw [hfloorB]
    push_cast
    ring
  · obtain ⟨t, ht⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    subst ht
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    rw [hmod]
    have hfloorA : ⌊5 * (((2 * t + 1 : ℕ) : ℚ) + 1) / 2⌋ = 5 * (t : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloorB : ⌊5 * (2 * (t : ℚ) + 1 + 1) / 2⌋ = 5 * (t : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloorC : ⌊5 * (2 * (t : ℚ) + 2) / 2⌋ = 5 * (t : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    try rw [hfloorA]
    push_cast
    try rw [hfloorB]
    try rw [hfloorC]
    push_cast
    ring
