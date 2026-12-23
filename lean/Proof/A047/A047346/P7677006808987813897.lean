import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+1-(2*n)%7]` -/
theorem A047346.P7677006808987813897.correct : A047346.P7677006808987813897.Spec := by
  intro n
  have hf : ∀ m : ℕ, P7677006808987813897.f1 m = (m : ℤ) + 1 - ((2 * m % 7 : ℕ) : ℤ) := by
    intro m
    simp [P7677006808987813897.f1]
  have hf7 : ∀ k r : ℕ, r < 7 →
      P7677006808987813897.f1 (7 * k + r) = 7 * (k : ℤ) + (r : ℤ) + 1 - ((2 * r % 7 : ℕ) : ℤ) := by
    intro k r hr
    rw [hf]
    have hmod : 2 * (7 * k + r) % 7 = 2 * r % 7 := by omega
    rw [hmod]
    push_cast
    ring
  have hp : ∀ j : ℕ, (∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) ↔
      (j % 7 = 0 ∨ j % 7 = 4) := by
    intro j
    constructor
    · intro hj
      generalize hk : j / 7 = k
      generalize hr : j % 7 = r
      have hj_eq : j = 7 * k + r := by omega
      have hrlt : r < 7 := by omega
      have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases hrcases with hr|hr|hr|hr|hr|hr|hr
      · exact Or.inl hr
      · exfalso
        have hlt : 7 * k < j := by omega
        have hle := hj (7 * k) hlt
        have ew := hf7 k 0 (by norm_num)
        have ej := hf7 k r hrlt
        rw [← hj_eq] at ej
        rw [hr] at ej
        norm_num at ew ej
        rw [ew, ej] at hle
        omega
      · exfalso
        have hlt : 7 * k < j := by omega
        have hle := hj (7 * k) hlt
        have ew := hf7 k 0 (by norm_num)
        have ej := hf7 k r hrlt
        rw [← hj_eq] at ej
        rw [hr] at ej
        norm_num at ew ej
        rw [ew, ej] at hle
        omega
      · exfalso
        have hlt : 7 * k < j := by omega
        have hle := hj (7 * k) hlt
        have ew := hf7 k 0 (by norm_num)
        have ej := hf7 k r hrlt
        rw [← hj_eq] at ej
        rw [hr] at ej
        norm_num at ew ej
        rw [ew, ej] at hle
        omega
      · exact Or.inr hr
      · exfalso
        have hlt : 7 * k + 4 < j := by omega
        have hle := hj (7 * k + 4) hlt
        have ew := hf7 k 4 (by norm_num)
        have ej := hf7 k r hrlt
        rw [← hj_eq] at ej
        rw [hr] at ej
        norm_num at ew ej
        rw [ew, ej] at hle
        omega
      · exfalso
        have hlt : 7 * k + 4 < j := by omega
        have hle := hj (7 * k + 4) hlt
        have ew := hf7 k 4 (by norm_num)
        have ej := hf7 k r hrlt
        rw [← hj_eq] at ej
        rw [hr] at ej
        norm_num at ew ej
        rw [ew, ej] at hle
        omega
    · intro hjmod l hl
      generalize hk : j / 7 = k
      generalize hr_eq : j % 7 = r
      have hj_eq : j = 7 * k + r := by omega
      have hrlt : r < 7 := by omega
      generalize hk2 : l / 7 = k2
      generalize hr2_eq : l % 7 = r2
      have hl_eq : l = 7 * k2 + r2 := by omega
      have hr2lt : r2 < 7 := by omega
      have ej := hf7 k r hrlt
      rw [← hj_eq] at ej
      have el := hf7 k2 r2 hr2lt
      rw [← hl_eq] at el
      have hrval : r = 0 ∨ r = 4 := by
        rcases hjmod with h|h
        · left; omega
        · right; omega
      have hr2cases : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 ∨ r2 = 6 := by omega
      rcases hrval with hr|hr <;> rcases hr2cases with h2|h2|h2|h2|h2|h2|h2 <;>
        rw [hr] at ej <;> rw [h2] at el <;> norm_num at ej el <;> rw [el, ej] <;> omega
  have hcsucc : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) (m + 1) =
      Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) m +
        (if (∀ l < m, P7677006808987813897.f1 l < P7677006808987813897.f1 m) then 1 else 0) := by
    intro m
    by_cases hm : ∀ l < m, P7677006808987813897.f1 l < P7677006808987813897.f1 m <;>
      simp [Nat.count, List.range_succ, List.countP_append, hm]
  have hcount_formula : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) m =
      2 * (m / 7) + (if 0 < m % 7 then 1 else 0) + (if 4 < m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      show Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) (m + 1) =
        2 * ((m + 1) / 7) + (if 0 < (m + 1) % 7 then 1 else 0) + (if 4 < (m + 1) % 7 then 1 else 0)
      have hmod1 : (m + 1) % 7 = (m % 7 + 1) % 7 := by omega
      have hdiv1 : (m + 1) / 7 = m / 7 + (m % 7 + 1) / 7 := by omega
      have hm_cases : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨
          m % 7 = 6 := by omega
      rcases hm_cases with hm|hm|hm|hm|hm|hm|hm <;>
        rw [hcsucc, ih, hmod1, hdiv1] <;>
        simp [hp m, hm] <;>
        omega
  have hcount7 : ∀ k : ℕ,
      Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) (7 * k) =
      2 * k := by
    intro k
    rw [hcount_formula]
    have hd : (7 * k) / 7 = k := by omega
    have hm : (7 * k) % 7 = 0 := by omega
    rw [hd, hm]
    simp
  have hcount74 : ∀ k : ℕ,
      Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j) (7 * k + 4) =
      2 * k + 1 := by
    intro k
    rw [hcount_formula]
    have hd : (7 * k + 4) / 7 = k := by omega
    have hm : (7 * k + 4) % 7 = 4 := by omega
    rw [hd, hm]
    simp
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hn|hn
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    have hnth : Nat.nth (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j)
        (2 * k) = 7 * k := by
      have hpred : ∀ l < 7 * k, P7677006808987813897.f1 l < P7677006808987813897.f1 (7 * k) :=
        (hp (7 * k)).mpr (Or.inl (by omega))
      have hnth0 : Nat.nth (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j)
          (Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j)
            (7 * k)) = 7 * k := by
        apply Nat.nth_count
        exact hpred
      rw [hcount7 k] at hnth0
      exact hnth0
    have ef : P7677006808987813897.f1 (7 * k) = 7 * (k : ℤ) + 1 := by
      have h := hf7 k 0 (by norm_num)
      simpa using h
    have hrhs : A047346 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
      have e1 : 2 * k + 1 - 1 = 2 * k := by omega
      simp only [A047346, A047346.P15338646507102872476.a,
        SequenceMachineLib.memo_apply, e1]
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P7677006808987813897.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth, ef, hrhs]
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    have hnth : Nat.nth (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j)
        (2 * k + 1) = 7 * k + 4 := by
      have hpred : ∀ l < 7 * k + 4, P7677006808987813897.f1 l < P7677006808987813897.f1 (7 * k + 4) :=
        (hp (7 * k + 4)).mpr (Or.inr (by omega))
      have hnth0 : Nat.nth (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j)
          (Nat.count (fun j => ∀ l < j, P7677006808987813897.f1 l < P7677006808987813897.f1 j)
            (7 * k + 4)) = 7 * k + 4 := by
        apply Nat.nth_count
        exact hpred
      rw [hcount74 k] at hnth0
      exact hnth0
    have ef : P7677006808987813897.f1 (7 * k + 4) = 7 * (k : ℤ) + 4 := by
      have h := hf7 k 4 (by norm_num)
      simpa using h
    have hrhs : A047346 (2 * k + 1 + 1) = 7 * (k : ℤ) + 4 := by
      have e1 : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
      simp only [A047346, A047346.P15338646507102872476.a,
        SequenceMachineLib.memo_apply, e1]
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P7677006808987813897.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth, ef, hrhs]
