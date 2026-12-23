import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(1, 2*n)/5]` -/
theorem A047218.P9555787961688649053.correct : A047218.P9555787961688649053.Spec := by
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
  have hf1 : ∀ j : ℕ, P9555787961688649053.f1 j = (2 * (j : ℚ) + 1) / 5 := by
    intro j
    show ((Nat.lor 1 (2 * j) : ℕ) : ℚ) / 5 = (2 * (j : ℚ) + 1) / 5
    rw [hlor (2 * j)]
    have h2 : 2 * j + (1 - (2 * j) % 2) = 2 * j + 1 := by omega
    rw [h2]
    push_cast
    ring
  have hpred : ∀ j : ℕ, (n : ℚ) < P9555787961688649053.f1 j ↔ (5 * n + 1) / 2 ≤ j := by
    intro j
    rw [hf1 j]
    have hnat : (5 * n + 1) / 2 ≤ j ↔ 5 * n < 2 * j + 1 := by omega
    rw [hnat]
    constructor
    · intro h
      have hq : (5 : ℚ) * (n : ℚ) < 2 * (j : ℚ) + 1 := by linarith
      have hq2 : ((5 * n : ℕ) : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq2
    · intro h
      have hq2 : ((5 * n : ℕ) : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq2
      linarith
  have hnth : Nat.nth (fun j => (n : ℚ) < P9555787961688649053.f1 j) 0 = (5 * n + 1) / 2 := by
    have hpred_eq : (fun j => (n : ℚ) < P9555787961688649053.f1 j) = (fun j => (5 * n + 1) / 2 ≤ j) := by
      funext j
      exact propext (hpred j)
    rw [hpred_eq]
    have hcount : Nat.count (fun j => (5 * n + 1) / 2 ≤ j) ((5 * n + 1) / 2) = 0 := by
      solve
        | simp [Nat.count_eq_zero]
        | simp only [Nat.count_eq_zero] <;> intro j hj <;> omega
        | unfold Nat.count <;> simp [Finset.filter_eq_empty_iff]
        | simp [Nat.count]
    have hinf : Set.Infinite {j | (5 * n + 1) / 2 ≤ j} := by
      solve
        | simp
        | exact Set.infinite_Ici
        | apply Set.infinite_of_forall_exists_gt <;> intro a <;> exact ⟨a + (5 * n + 1) / 2 + 1, (by simp only [Set.mem_setOf_eq]; omega), (by omega)⟩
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
  have ha_nat : P9555787961688649053.a n = (5 * n + 1) / 2 := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P9555787961688649053.f1 j) 0 = (5 * n + 1) / 2
    rw [SequenceMachineLib.nth_eq, hnth]
  rw [ha_nat]
  set t := (5 * n + 1) / 2 with ht
  have ht1 : 2 * t ≤ 5 * n + 1 := by rw [ht]; omega
  have ht2 : 5 * n + 1 < 2 * t + 2 := by rw [ht]; omega
  simp only [A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [eq_sub_iff_add_eq]
  symm
  rw [Int.floor_eq_iff]
  constructor
  · have h1q : (2 : ℚ) * (t : ℚ) ≤ 5 * (n : ℚ) + 1 := by exact_mod_cast ht1
    push_cast
    linarith
  · have h2q : (5 : ℚ) * (n : ℚ) + 1 < 2 * (t : ℚ) + 2 := by exact_mod_cast ht2
    push_cast
    linarith
