import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3*n]+or(1, n)` -/
theorem A047221.P7330645104787261785.correct : A047221.P7330645104787261785.Spec := by
  classical
  have hf1 : ∀ j, P7330645104787261785.f1 j = 3 * j := by
    intro j
    simp [P7330645104787261785.f1]
  have hp : ∀ x : ℕ, (∀ j, P7330645104787261785.f1 j ≠ x) ↔ x % 3 = 1 ∨ x % 3 = 2 := by
    intro x
    constructor
    · intro h
      have hne : x % 3 ≠ 0 := by
        intro hx
        apply h (x / 3)
        rw [hf1]
        have hd := Nat.div_add_mod x 3
        omega
      have hlt : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
      omega
    · intro h j hj
      rw [hf1] at hj
      have hd := Nat.div_add_mod x 3
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P7330645104787261785.f1 j ≠ x) m =
      2 * (m / 3) + (if m % 3 = 2 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hd1 := Nat.div_add_mod m 3
      have hd2 := Nat.div_add_mod (m + 1) 3
      by_cases hm : ∀ j, P7330645104787261785.f1 j ≠ m
      · rw [if_pos hm]
        have hmmod := (hp m).mp hm
        by_cases h1 : m % 3 = 2 <;> by_cases h2 : (m + 1) % 3 = 2 <;> simp [h1, h2] <;> omega
      · rw [if_neg hm]
        have hmmod : ¬ (m % 3 = 1 ∨ m % 3 = 2) := by
          intro hh
          exact hm ((hp m).mpr hh)
        by_cases h1 : m % 3 = 2 <;> by_cases h2 : (m + 1) % 3 = 2 <;> simp [h1, h2] <;> omega
  have hinf : {x : ℕ | ∀ j, P7330645104787261785.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨3 * (a + 1) + 1, ?_, by omega⟩
    apply (hp _).mpr
    left
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P7330645104787261785.f1 j ≠ x) n =
      3 * (n / 2) + (n % 2) + 1 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    have hmemmod := (hp _).mp hmem
    have hd3 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P7330645104787261785.f1 j ≠ x) n) 3
    have hd2 := Nat.div_add_mod n 2
    rcases hmemmod with hm | hm <;> split at hc <;> omega
  have hlor : ∀ n : ℕ, Nat.lor 1 n = if n % 2 = 0 then n + 1 else n := by
    intro n
    by_cases hn : n % 2 = 0
    · rw [if_pos hn]
      have hodd : (n + 1) % 2 = 1 := by omega
      apply Nat.eq_of_testBit_eq
      intro i
      show (1 ||| n).testBit i = (n + 1).testBit i
      rw [Nat.testBit_lor]
      cases i with
      | zero => simp [Nat.testBit, hn, hodd]
      | succ i =>
        have h1 : Nat.testBit 1 (i + 1) = false := by
          have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i + 1) (by omega)
          simpa using hh
        rw [h1, Nat.testBit_succ, Nat.testBit_succ]
        simp only [Bool.false_or]
        have hdiv : n / 2 = (n + 1) / 2 := by omega
        rw [hdiv]
    · rw [if_neg hn]
      have hn1 : n % 2 = 1 := by
        have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
      apply Nat.eq_of_testBit_eq
      intro i
      show (1 ||| n).testBit i = n.testBit i
      rw [Nat.testBit_lor]
      cases i with
      | zero => simp [Nat.testBit, hn1]
      | succ i =>
        have h1 : Nat.testBit 1 (i + 1) = false := by
          have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i + 1) (by omega)
          simpa using hh
        rw [h1]
        simp
  have hB0 : P6161046790502155535.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2] (fun n a => (5 * n : ℤ) - a (n - 1)) (n := 0) (by decide)
    simpa [P6161046790502155535.a] using h
  have hBsucc : ∀ m : ℕ, P6161046790502155535.a (m + 1) =
      5 * ((m + 1 : ℕ) : ℤ) - P6161046790502155535.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le [2] (fun n a => (5 * n : ℤ) - a (n - 1))
      (n := m + 1) (Nat.le_add_left 1 m)
    simp only [P6161046790502155535.a]
    rw [h]
    simp
  have hpair : ∀ k : ℕ, P6161046790502155535.a (2 * k) = ((5 * k + 2 : ℕ) : ℤ) ∧
      P6161046790502155535.a (2 * k + 1) = ((5 * k + 3 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hB0
      · simpa [hB0] using hBsucc 0
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h1 : P6161046790502155535.a (2 * (k + 1)) = ((5 * (k + 1) + 2 : ℕ) : ℤ) := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hBsucc (2 * k + 1), ih2]
        push_cast
        ring
      have h2 : P6161046790502155535.a (2 * (k + 1) + 1) = ((5 * (k + 1) + 3 : ℕ) : ℤ) := by
        rw [hBsucc (2 * (k + 1)), h1]
        push_cast
        ring
      exact ⟨h1, h2⟩
  intro n
  have htarget : A047221 (n + 1) = P6161046790502155535.a n := by
    simp [A047221]
  rw [htarget]
  have hex : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hex with ⟨k, rfl | rfl⟩
  · have ha_nat : P7330645104787261785.a (2 * k) = 5 * k + 2 := by
      simp only [P7330645104787261785.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      rw [hn_th (2 * k), hlor (2 * k)]
      have e1 : (2 * k) / 2 = k := by omega
      have e2 : (2 * k) % 2 = 0 := by omega
      rw [if_pos e2, e1, e2]
      omega
    rw [ha_nat, (hpair k).1]
  · have ha_nat : P7330645104787261785.a (2 * k + 1) = 5 * k + 3 := by
      simp only [P7330645104787261785.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      rw [hn_th (2 * k + 1), hlor (2 * k + 1)]
      have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : (2 * k + 1) % 2 = 1 := by omega
      have e3 : ¬ (2 * k + 1) % 2 = 0 := by omega
      rw [if_neg e3, e1, e2]
      omega
    rw [ha_nat, (hpair k).2]
