import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(3, n)]+2+n` -/
theorem A047292.P8726993022220673027.correct : A047292.P8726993022220673027.Spec := by
  classical
  have hf1 : ∀ j, P8726993022220673027.f1 j = Nat.lor 3 j := by
    intro j
    simp [P8726993022220673027.f1]
  have hbits : ∀ x : ℕ, (Nat.testBit x 0 = true ∧ Nat.testBit x 1 = true) ↔ x % 4 = 3 := by
    intro x
    have hmod0 : Nat.testBit x 0 = Nat.testBit (x % 4) 0 := by
      have h := Nat.testBit_mod_two_pow x 2 0
      simpa using h.symm
    have hmod1 : Nat.testBit x 1 = Nat.testBit (x % 4) 1 := by
      have h := Nat.testBit_mod_two_pow x 2 1
      simpa using h.symm
    constructor
    · intro hb
      have hrx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hrx with hrx | hrx | hrx | hrx
      · exfalso
        rw [hrx] at hmod0
        rw [hmod0] at hb
        exact absurd hb.1 (by decide)
      · exfalso
        rw [hrx] at hmod1
        rw [hmod1] at hb
        exact absurd hb.2 (by decide)
      · exfalso
        rw [hrx] at hmod0
        rw [hmod0] at hb
        exact absurd hb.1 (by decide)
      · exact hrx
    · intro hx
      rw [hmod0, hmod1, hx]
      constructor <;> decide
  have hp : ∀ x : ℕ, (∀ j, P8726993022220673027.f1 j ≠ x) ↔ x % 4 ≠ 3 := by
    intro x
    constructor
    · intro h hx3
      apply h x
      rw [hf1]
      have hb := (hbits x).mpr hx3
      apply Nat.eq_of_testBit_eq
      intro i
      show (3 ||| x).testBit i = x.testBit i
      rw [Nat.testBit_lor]
      have h3i : Nat.testBit 3 i = (Nat.testBit 1 i || Nat.testBit 2 i) := by
        have heq : (3 : ℕ) = 1 ||| 2 := by decide
        rw [heq, Nat.testBit_lor]
      rw [h3i]
      by_cases hi0 : i = 0
      · subst hi0
        have h10 : Nat.testBit 1 0 = true := by decide
        simp [h10, hb.1]
      · by_cases hi1 : i = 1
        · subst hi1
          have h21 : Nat.testBit 2 1 = true := by decide
          simp [h21, hb.2]
        · have h1i : Nat.testBit 1 i = false := by
            have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (by omega)
            simpa using hh
          have h2i : Nat.testBit 2 i = false := by
            have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i) (by omega)
            simpa using hh
          simp [h1i, h2i]
    · intro hx3 j hj
      rw [hf1] at hj
      have hb0 : Nat.testBit x 0 = true := by
        rw [← hj]
        show Nat.testBit (3 ||| j) 0 = true
        rw [Nat.testBit_lor]
        have h30 : Nat.testBit 3 0 = true := by decide
        simp [h30]
      have hb1 : Nat.testBit x 1 = true := by
        rw [← hj]
        show Nat.testBit (3 ||| j) 1 = true
        rw [Nat.testBit_lor]
        have h31 : Nat.testBit 3 1 = true := by decide
        simp [h31]
      exact hx3 ((hbits x).mp ⟨hb0, hb1⟩)
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P8726993022220673027.f1 j ≠ x) m =
      3 * (m / 4) + min (m % 4) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P8726993022220673027.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 3 := by
          have hnot : ¬ (m % 4 ≠ 3) := fun hh => hm ((hp m).mpr hh)
          omega
        omega
  have hinf : {x : ℕ | ∀ j, P8726993022220673027.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P8726993022220673027.f1 j ≠ x) n =
      4 * (n / 3) + (n % 3) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P8726993022220673027.f1 j ≠ x) n)] at hc
    have hmem4 := (hp _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P8726993022220673027.f1 j ≠ x) n) 4
    have h2 := Nat.div_add_mod n 3
    have hlt1 : Nat.nth (fun x => ∀ j, P8726993022220673027.f1 j ≠ x) n % 4 < 4 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  intro n
  have ha : P8726993022220673027.a n = 4 * (n / 3) + (n % 3) + 2 + n := by
    simp only [P8726993022220673027.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hA : A047292 (n + 1) = A047292.P3975331011880897353.a n := by simp [A047292]
  rw [ha, hA]
  simp only [A047292.P3975331011880897353.a, SequenceMachineLib.memo_apply]
  have hex : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  rcases hex with ⟨k, rfl | rfl | rfl⟩
  · have e1 : 3 * k / 3 = k := by omega
    have e2 : (3 * k) % 3 = 0 := by omega
    rw [e1, e2]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have e1 : (3 * k + 1) / 3 = k := by omega
    have e2 : (3 * k + 1) % 3 = 1 := by omega
    rw [e1, e2]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have e1 : (3 * k + 2) / 3 = k := by omega
    have e2 : (3 * k + 2) % 3 = 2 := by omega
    rw [e1, e2]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
