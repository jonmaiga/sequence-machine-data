import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, n)*3]` -/
theorem A047263.P2548619290313192348.correct : A047263.P2548619290313192348.Spec := by
  classical
  have hf1 : ∀ j, P2548619290313192348.f1 j = Nat.lor 1 j * 3 := by
    intro j
    simp [P2548619290313192348.f1]
  have hlor_odd : ∀ j, (Nat.lor 1 j) % 2 = 1 := by
    intro j
    have h10 : Nat.testBit 1 0 = true := by decide
    have ht : Nat.testBit (Nat.lor 1 j) 0 = true := by
      show (1 ||| j).testBit 0 = true
      rw [Nat.testBit_lor]
      simp [h10]
    have hmod : Nat.testBit (Nat.lor 1 j) 0 =
        Nat.testBit ((Nat.lor 1 j) % 2) 0 := by
      have h := Nat.testBit_mod_two_pow (Nat.lor 1 j) 1 0
      simpa using h.symm
    have hrx : (Nat.lor 1 j) % 2 = 0 ∨ (Nat.lor 1 j) % 2 = 1 := by omega
    rcases hrx with hrx | hrx
    · have ht2 : Nat.testBit ((Nat.lor 1 j) % 2) 0 = true := by
        rw [← hmod]
        exact ht
      rw [hrx] at ht2
      simp at ht2
    · exact hrx
  have hlor_of_odd : ∀ y, y % 2 = 1 → Nat.lor 1 y = y := by
    intro y hy
    have hy0 : Nat.testBit y 0 = true := by
      have hmod : Nat.testBit y 0 = Nat.testBit (y % 2) 0 := by
        have h := Nat.testBit_mod_two_pow y 1 0
        simpa using h.symm
      rw [hmod, hy]
      decide
    apply Nat.eq_of_testBit_eq
    intro i
    show (1 ||| y).testBit i = y.testBit i
    rw [Nat.testBit_lor]
    by_cases hi : i = 0
    · subst hi
      simp [hy0]
    · have h1i : Nat.testBit 1 i = false := by
        have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (by omega)
        simpa using hh
      simp [h1i]
  have hp : ∀ x : ℕ, (∀ j, P2548619290313192348.f1 j ≠ x) ↔ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro h hx3
      apply h (x / 3)
      rw [hf1]
      have hodd : (x / 3) % 2 = 1 := by omega
      rw [hlor_of_odd (x / 3) hodd]
      omega
    · intro hx j hj
      rw [hf1] at hj
      have hodd := hlor_odd j
      apply hx
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P2548619290313192348.f1 j ≠ x) m =
        m - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P2548619290313192348.f1 j ≠ m
      · rw [if_pos hm]
        have hm6 : m % 6 ≠ 3 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm6 : m % 6 = 3 := by
          by_contra hc
          exact hm ((hp m).mpr hc)
        omega
  have hinf : {x : ℕ | ∀ j, P2548619290313192348.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1), (hp _).mpr (by omega), by omega⟩
  have hn_th : ∀ n : ℕ,
      Nat.nth (fun x => ∀ j, P2548619290313192348.f1 j ≠ x) n =
        n + (n + 2) / 5 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P2548619290313192348.f1 j ≠ x) n)] at hc
    have hm6 := (hp _).mp hmem
    omega
  intro n
  have ha : P2548619290313192348.a n = n + (n + 2) / 5 := by
    simp only [P2548619290313192348.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hA : A047263 (n + 1) = A047263.P10177617567604490545.a n := by
    simp [A047263]
  rw [ha, hA]
  simp only [A047263.P10177617567604490545.a, SequenceMachineLib.memo_apply]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
  have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr5 with rfl | rfl | rfl | rfl | rfl
  · have e1 : (5 * k + 0 + 2) / 5 = k := by omega
    have hfloor : ⌊(((5 * k + 0 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, hfloor]
    push_cast
    ring
  · have e1 : (5 * k + 1 + 2) / 5 = k := by omega
    have hfloor : ⌊(((5 * k + 1 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, hfloor]
    push_cast
    ring
  · have e1 : (5 * k + 2 + 2) / 5 = k := by omega
    have hfloor : ⌊(((5 * k + 2 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, hfloor]
    push_cast
    ring
  · have e1 : (5 * k + 3 + 2) / 5 = k + 1 := by omega
    have hfloor : ⌊(((5 * k + 3 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, hfloor]
    push_cast
    ring
  · have e1 : (5 * k + 4 + 2) / 5 = k + 1 := by omega
    have hfloor : ⌊(((5 * k + 4 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, hfloor]
    push_cast
    ring
