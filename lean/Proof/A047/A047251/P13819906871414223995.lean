import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[xor(1, or(1, 3*n))]` -/
theorem A047251.P13819906871414223995.correct : A047251.P13819906871414223995.Spec := by
  intro n
  classical
  have hf_eq : ∀ j : ℕ, P13819906871414223995.f1 j = 2 * ((3 * j) / 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    have hfx : P13819906871414223995.f1 j = 1 ^^^ (1 ||| (3 * j)) := rfl
    have hdiv : (2 * ((3 * j) / 2)) / 2 = (3 * j) / 2 := by omega
    cases i with
    | zero =>
      rw [hfx, Nat.testBit_xor, Nat.testBit_lor]
      have h1 : Nat.testBit (1 : ℕ) 0 = true := by decide
      have hR : Nat.testBit (2 * ((3 * j) / 2)) 0 = false := by
        simp [Nat.testBit_zero]
      rw [h1, hR]
      simp
    | succ i =>
      rw [hfx, Nat.testBit_xor, Nat.testBit_lor]
      simp [Nat.testBit_succ, hdiv]
  have hf_even : ∀ k : ℕ, P13819906871414223995.f1 (2 * k) = 6 * k := by
    intro k
    rw [hf_eq]
    omega
  have hf_odd : ∀ k : ℕ, P13819906871414223995.f1 (2 * k + 1) = 6 * k + 2 := by
    intro k
    rw [hf_eq]
    omega
  have hp_iff : ∀ x : ℕ, (∀ j, P13819906871414223995.f1 j ≠ x) ↔ x % 6 ≠ 0 ∧ x % 6 ≠ 2 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        apply h (2 * (x / 6))
        rw [hf_even]
        omega
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [hf_odd]
        omega
    · intro hx j hj
      obtain ⟨hx0, hx2⟩ := hx
      by_cases hpar : j % 2 = 0
      · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
        rw [hk, hf_even] at hj
        omega
      · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
        rw [hk, hf_odd] at hj
        omega
  have hseed : ∀ k (h : k < 4), P12400982931357912050.a k =
      ([1, 3, 4, 5] : List ℤ)[k]'(by simpa using h) := by
    intro k hk
    simp only [P12400982931357912050.a]
    exact SequenceMachineLib.rec_of_lt _ _ hk
  have hrecC : ∀ m : ℕ, ((m + 2 * (m / 4) + 1 + min (m % 4) 1 : ℕ) : ℤ) =
      P12400982931357912050.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m <;> rw [hseed _ (by norm_num)] <;> decide
      · have hm4 : 4 ≤ m := by omega
        have hstep : P12400982931357912050.a m =
            2 * P12400982931357912050.a (m - 1) - 2 * P12400982931357912050.a (m - 2) +
              2 * P12400982931357912050.a (m - 3) - P12400982931357912050.a (m - 4) := by
          have hle : ([1, 3, 4, 5] : List ℤ).length ≤ m := hm4
          have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5] : List ℤ)
            (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) hle
          simp only [P12400982931357912050.a]
          rw [h]
          simp [show m - 1 < m by omega, show m - 2 < m by omega,
            show m - 3 < m by omega, show m - 4 < m by omega]
        rw [hstep, ← IH (m - 1) (by omega), ← IH (m - 2) (by omega),
          ← IH (m - 3) (by omega), ← IH (m - 4) (by omega)]
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P13819906871414223995.f1 j ≠ x) m =
        m - (2 * (m / 6) + min (m % 6) 1 + min (m % 6 - 2) 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 0 ∨ m % 6 = 2
      · have hp : ¬ ∀ j, P13819906871414223995.f1 j ≠ m := by
          intro hpall
          obtain ⟨h0, h2⟩ := (hp_iff m).mp hpall
          rcases hm with hm | hm
          · exact h0 hm
          · exact h2 hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P13819906871414223995.f1 j ≠ m :=
          (hp_iff m).mpr ⟨fun h => hm (Or.inl h), fun h => hm (Or.inr h)⟩
        rw [if_pos hp]
        omega
  have hcand : Nat.count (fun x => ∀ j, P13819906871414223995.f1 j ≠ x)
      (n + 2 * (n / 4) + 1 + min (n % 4) 1) = n := by
    rw [hcount]
    omega
  have hpC : ∀ j, P13819906871414223995.f1 j ≠ (n + 2 * (n / 4) + 1 + min (n % 4) 1) :=
    (hp_iff _).mpr ⟨by omega, by omega⟩
  have hnth : Nat.nth (fun x => ∀ j, P13819906871414223995.f1 j ≠ x) n =
      n + 2 * (n / 4) + 1 + min (n % 4) 1 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P13819906871414223995.f1 j ≠ x) hpC
    rw [hcand] at h
    exact h
  have ha_eq : P13819906871414223995.a n =
      Nat.nth (fun x => ∀ j, P13819906871414223995.f1 j ≠ x) n := by
    simp only [P13819906871414223995.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hrhs : A047251 (n + 1) = P12400982931357912050.a n := by
    simp only [A047251, Nat.add_sub_cancel]
  rw [ha_eq, hnth, hrhs]
  exact hrecC n
