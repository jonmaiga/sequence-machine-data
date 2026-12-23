import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*comp[3*n]]` -/
theorem A047273.P14117545181556027594.correct : A047273.P14117545181556027594.Spec := by
  intro n
  classical
  have hf2 : ∀ j : ℕ, A047273.P14117545181556027594.f2 j = 3 * j := by
    intro j
    simp only [A047273.P14117545181556027594.f2, SequenceMachineLib.memo_apply]
  have hp2_iff : ∀ x : ℕ, (∀ j, A047273.P14117545181556027594.f2 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 3)
      rw [hf2 (x / 3)]
      omega
    · intro hx j hj
      rw [hf2 j] at hj
      omega
  have hcount2 : ∀ m : ℕ, Nat.count (fun x => ∀ j, A047273.P14117545181556027594.f2 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 3 = 0
      · have hpm : ¬ ∀ j, A047273.P14117545181556027594.f2 j ≠ m := fun hp => (hp2_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, A047273.P14117545181556027594.f2 j ≠ m := (hp2_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hnth2 : ∀ k : ℕ, Nat.nth (fun x => ∀ j, A047273.P14117545181556027594.f2 j ≠ x) k = 3 * (k / 2) + 1 + k % 2 := by
    intro k
    have hpC : ∀ j, A047273.P14117545181556027594.f2 j ≠ 3 * (k / 2) + 1 + k % 2 := (hp2_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, A047273.P14117545181556027594.f2 j ≠ x) (3 * (k / 2) + 1 + k % 2) = k := by
      rw [hcount2]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, A047273.P14117545181556027594.f2 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hf1_formula : ∀ j : ℕ, A047273.P14117545181556027594.f1 j = 2 * (3 * (j / 2) + 1 + j % 2) := by
    intro j
    simp only [A047273.P14117545181556027594.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth2 j]
  have hp1_iff : ∀ x : ℕ, (∀ j, A047273.P14117545181556027594.f1 j ≠ x) ↔ x % 6 ≠ 2 ∧ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 6))
        rw [hf1_formula (2 * (x / 6))]
        omega
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [hf1_formula (2 * (x / 6) + 1)]
        omega
    · rintro ⟨h2, h4⟩ j hj
      rw [hf1_formula j] at hj
      omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun x => ∀ j, A047273.P14117545181556027594.f1 j ≠ x) m = m - (2 * (m / 6) + (if m % 6 > 2 then 1 else 0) + (if m % 6 > 4 then 1 else 0)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 2 ∨ m % 6 = 4
      · have hpm : ¬ ∀ j, A047273.P14117545181556027594.f1 j ≠ m := by
          intro hp
          obtain ⟨h2, h4⟩ := (hp1_iff m).mp hp
          rcases hm with h | h
          · exact h2 h
          · exact h4 h
        rw [if_neg hpm]
        split_ifs <;> omega
      · have hm' : m % 6 ≠ 2 ∧ m % 6 ≠ 4 := not_or.mp hm
        have hpm : ∀ j, A047273.P14117545181556027594.f1 j ≠ m := (hp1_iff m).mpr hm'
        rw [if_pos hpm]
        split_ifs <;> omega
  have ha_formula : ∀ k : ℕ, A047273.P14117545181556027594.a k = 6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 1 else if k % 4 = 2 then 3 else 5) := by
    intro k
    have hpC : ∀ j, A047273.P14117545181556027594.f1 j ≠ 6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 1 else if k % 4 = 2 then 3 else 5) := by
      rw [hp1_iff]
      constructor <;> split_ifs <;> omega
    have hcountC : Nat.count (fun x => ∀ j, A047273.P14117545181556027594.f1 j ≠ x) (6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 1 else if k % 4 = 2 then 3 else 5)) = k := by
      rw [hcount1]
      split_ifs <;> omega
    simp only [A047273.P14117545181556027594.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    have h := Nat.nth_count (p := fun x => ∀ j, A047273.P14117545181556027594.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hR : ∀ n : ℕ, A047273.P5050912492785340480.a n = ((6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else if n % 4 = 2 then 3 else 5) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [A047273.P5050912492785340480.a, SequenceMachineLib.rec_of_lt]
      · have hn4 : 4 ≤ n := by omega
        have hle : ([0, 1, 3, 5] : List ℤ).length ≤ n := by simpa using hn4
        have hrec : A047273.P5050912492785340480.a n = 2 * A047273.P5050912492785340480.a (n - 1) - 2 * A047273.P5050912492785340480.a (n - 2) + 2 * A047273.P5050912492785340480.a (n - 3) - A047273.P5050912492785340480.a (n - 4) := by
          simp only [A047273.P5050912492785340480.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [show n - 1 < n by omega, show n - 2 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
        rw [hrec, IH (n - 1) (by omega), IH (n - 2) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        have hnmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hnmod with h | h | h | h
        · have e1 : (n - 1) % 4 = 3 := by omega
          have e2 : (n - 2) % 4 = 2 := by omega
          have e3 : (n - 3) % 4 = 1 := by omega
          have e4 : (n - 4) % 4 = 0 := by omega
          rw [h, e1, e2, e3, e4]
          simp
          omega
        · have e1 : (n - 1) % 4 = 0 := by omega
          have e2 : (n - 2) % 4 = 3 := by omega
          have e3 : (n - 3) % 4 = 2 := by omega
          have e4 : (n - 4) % 4 = 1 := by omega
          rw [h, e1, e2, e3, e4]
          simp
          omega
        · have e1 : (n - 1) % 4 = 1 := by omega
          have e2 : (n - 2) % 4 = 0 := by omega
          have e3 : (n - 3) % 4 = 3 := by omega
          have e4 : (n - 4) % 4 = 2 := by omega
          rw [h, e1, e2, e3, e4]
          simp
          omega
        · have e1 : (n - 1) % 4 = 2 := by omega
          have e2 : (n - 2) % 4 = 1 := by omega
          have e3 : (n - 3) % 4 = 0 := by omega
          have e4 : (n - 4) % 4 = 3 := by omega
          rw [h, e1, e2, e3, e4]
          simp
          omega
  have htarget : A047273 (n + 1) = A047273.P5050912492785340480.a n := by
    simp only [A047273, Nat.add_sub_cancel]
  rw [ha_formula n, htarget, hR n]
