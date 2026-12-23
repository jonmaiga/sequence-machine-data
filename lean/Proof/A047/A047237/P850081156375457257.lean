import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3*(n+1)-n%2]` -/
theorem A047237.P850081156375457257.correct : A047237.P850081156375457257.Spec := by
  classical
  intro n
  have hf : ∀ j, P850081156375457257.f1 j =
      (3 * (j + 1) : ℤ) - ((j % 2 : ℕ) : ℤ) := by
    intro j
    simp [P850081156375457257.f1]
  have hiff : ∀ x : ℕ, (∀ j, P850081156375457257.f1 j ≠ (x : ℤ)) ↔
      x % 6 ≠ 3 ∧ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        apply hx (2 * (x / 6))
        rw [hf]
        omega
      · intro hmod
        apply hx (2 * (x / 6) + 1)
        rw [hf]
        omega
    · intro hx j hj
      obtain ⟨h3, h5⟩ := hx
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P850081156375457257.f1 j ≠ (x : ℤ)) m =
        m - 2 * (m / 6) - (if 4 ≤ m % 6 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm3 : m % 6 = 3
      · have hp : ¬ (∀ j, P850081156375457257.f1 j ≠ (m : ℤ)) :=
          fun h => ((hiff m).mp h).1 hm3
        rw [if_neg hp]
        split <;> split <;> omega
      · by_cases hm5 : m % 6 = 5
        · have hp : ¬ (∀ j, P850081156375457257.f1 j ≠ (m : ℤ)) :=
            fun h => ((hiff m).mp h).2 hm5
          rw [if_neg hp]
          split <;> split <;> omega
        · have hp : ∀ j, P850081156375457257.f1 j ≠ (m : ℤ) :=
            (hiff m).mpr ⟨hm3, hm5⟩
          rw [if_pos hp]
          split <;> split <;> omega
  have hgmod : (6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4)) % 6 =
      (if n % 4 = 3 then 4 else n % 4) := by
    by_cases hr : n % 4 = 3
    · rw [if_pos hr]
      omega
    · rw [if_neg hr]
      omega
  have hgdiv : (6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4)) / 6 = n / 4 := by
    by_cases hr : n % 4 = 3
    · rw [if_pos hr]
      omega
    · rw [if_neg hr]
      omega
  have hp_g : ∀ j, P850081156375457257.f1 j ≠
      (((6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4) : ℕ)) : ℤ) := by
    apply (hiff _).mpr
    rw [hgmod]
    constructor
    · by_cases hr : n % 4 = 3
      · rw [if_pos hr]
        omega
      · rw [if_neg hr]
        exact hr
    · by_cases hr : n % 4 = 3
      · rw [if_pos hr]
        omega
      · rw [if_neg hr]
        omega
  have hcount_g : Nat.count
      (fun x : ℕ => ∀ j, P850081156375457257.f1 j ≠ (x : ℤ))
      (6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4)) = n := by
    rw [hcount, hgdiv, hgmod]
    by_cases hr : n % 4 = 3
    · rw [if_pos hr]
      have h44 : (4 : ℕ) ≤ 4 := by omega
      rw [if_pos h44]
      omega
    · rw [if_neg hr]
      by_cases h4 : 4 ≤ n % 4
      · rw [if_pos h4]
        omega
      · rw [if_neg h4]
        omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P850081156375457257.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4) := by
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P850081156375457257.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P850081156375457257.a n =
      6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4) := by
    simp only [P850081156375457257.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hb : ∀ m, A047237.P11499323888522605392.a m =
      6 * (m / 4) + (if m % 4 = 3 then 4 else m % 4) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;>
          simp [A047237.P11499323888522605392.a, SequenceMachineLib.rec_of_lt]
      · have hrec : A047237.P11499323888522605392.a m =
            A047237.P11499323888522605392.a (m - 4) + 6 := by
          have h : SequenceMachineLib.rec ([0, 1, 2, 4] : List ℕ)
                (fun n a => a (n - 4) + 6) m =
              (fun n a => a (n - 4) + 6) m
                (fun i => if i < m then
                  SequenceMachineLib.rec ([0, 1, 2, 4] : List ℕ)
                    (fun n a => a (n - 4) + 6) i else 0) :=
            SequenceMachineLib.rec_of_le _ _ (by simp; omega)
          simp only [A047237.P11499323888522605392.a]
          rw [h]
          simp [show m - 4 < m by omega]
        rw [hrec, ih (m - 4) (by omega)]
        by_cases hr : m % 4 = 3
        · have hr' : (m - 4) % 4 = 3 := by omega
          rw [if_pos hr, if_pos hr']
          omega
        · have hr' : ¬ (m - 4) % 4 = 3 := by omega
          rw [if_neg hr, if_neg hr']
          omega
  have hRHS : A047237 (n + 1) =
      (((6 * (n / 4) + (if n % 4 = 3 then 4 else n % 4) : ℕ)) : ℤ) := by
    simp only [A047237, Nat.add_sub_cancel]
    rw [hb n]
  rw [ha, hRHS]
