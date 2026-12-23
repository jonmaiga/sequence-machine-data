import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A017017(n), A047314(n+1)]` -/
theorem A047310.P4460412261128562419.correct : A047310.P4460412261128562419.Spec := by
  classical
  set B : ℕ → ℤ := SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] with hB
  set F1 : ℕ → ℤ := P4460412261128562419.f1 with hF1def
  set F2 : ℕ → ℤ := P4460412261128562419.f2 with hF2def
  have hBapply : ∀ n : ℕ, B n = [0, 1, 3, 1, 1, 1].getD n 0 -
      ∑ i ∈ Finset.range n, [1, -1, 0, 0, 0, -1, 1].getD (n - i) 0 * B i := by
    intro n
    rw [hB]
    exact SequenceMachineLib.ogf_apply _ _ n
  have hb0 : B 0 = 0 := by
    rw [hBapply 0]
    simp
  have hb1 : B 1 = 1 := by
    rw [hBapply 1]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : B 2 = 4 := by
    rw [hBapply 2]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : B 3 = 5 := by
    rw [hBapply 3]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : B 4 = 6 := by
    rw [hBapply 4]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : B 5 = 7 := by
    rw [hBapply 5]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hrec : ∀ m : ℕ, B (m + 6) = B (m + 5) + B (m + 1) - B m := by
    intro m
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 6)
      (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
    rw [← hB] at h
    simp [Finset.sum_range_succ] at h
    linarith
  have hperiod : ∀ n : ℕ, B (n + 5) = B n + 7 := by
    intro n
    induction n with
    | zero => simp [hb0, hb5]
    | succ m ih =>
      rw [show m + 1 + 5 = m + 6 by ring, hrec m, ih]
      ring
  have hrep : ∀ q r : ℕ, B (r + 5 * q) = B r + 7 * (q : ℤ) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 5 * (q + 1) = (r + 5 * q) + 5 by ring, hperiod, ih]
      push_cast
      ring
  have hf1 : ∀ j : ℕ, F1 j = 7 * (j : ℤ) + 3 := by
    intro j
    simp only [hF1def, P4460412261128562419.f1, SequenceMachineLib.memo_apply, A017017,
      A017017.P16632027915442464889.a]
    push_cast; ring
  have hf2 : ∀ j : ℕ, F2 j = B j := by
    intro j
    simp only [hF2def, P4460412261128562419.f2, SequenceMachineLib.memo_apply, A047314,
      A047314.P876396491960630630.a, Nat.add_sub_cancel, ← hB]
  have hBdecomp : ∀ j : ℕ, B j = B (j % 5) + 7 * ((j / 5 : ℕ) : ℤ) := by
    intro j
    have h := hrep (j / 5) (j % 5)
    rwa [Nat.mod_add_div] at h
  have hBprop : ∀ j : ℕ, 0 ≤ B j ∧ B j % 7 ≠ 2 := by
    intro j
    have hd := hBdecomp j
    rcases (show j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 by omega) with
      h | h | h | h | h <;> simp only [h, hb0, hb1, hb2, hb3, hb4] at hd <;> omega
  have hBsurj : ∀ x : ℕ, x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 →
      ∃ j : ℕ, B j = (x : ℤ) := by
    intro x hx
    rcases hx with h | h | h | h | h
    · exact ⟨5 * (x / 7) + 0, by
        rw [show 5 * (x / 7) + 0 = 0 + 5 * (x / 7) by ring, hrep, hb0]; push_cast; omega⟩
    · exact ⟨5 * (x / 7) + 1, by
        rw [show 5 * (x / 7) + 1 = 1 + 5 * (x / 7) by ring, hrep, hb1]; push_cast; omega⟩
    · exact ⟨5 * (x / 7) + 2, by
        rw [show 5 * (x / 7) + 2 = 2 + 5 * (x / 7) by ring, hrep, hb2]; push_cast; omega⟩
    · exact ⟨5 * (x / 7) + 3, by
        rw [show 5 * (x / 7) + 3 = 3 + 5 * (x / 7) by ring, hrep, hb3]; push_cast; omega⟩
    · exact ⟨5 * (x / 7) + 4, by
        rw [show 5 * (x / 7) + 4 = 4 + 5 * (x / 7) by ring, hrep, hb4]; push_cast; omega⟩
  have hp : ∀ x : ℕ, ((∃ j : ℕ, F1 j = (x : ℤ)) ∨ ∃ j : ℕ, F2 j = (x : ℤ)) ↔ x % 7 ≠ 2 := by
    intro x
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1] at hj
        omega
      · rw [hf2] at hj
        have hbj := hBprop j
        rw [hj] at hbj
        obtain ⟨-, h2⟩ := hbj
        omega
    · intro hx
      have hc : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hc with h | h | h | h | h | h
      · right
        obtain ⟨j, hj⟩ := hBsurj x (by omega)
        exact ⟨j, by rw [hf2]; exact hj⟩
      · right
        obtain ⟨j, hj⟩ := hBsurj x (by omega)
        exact ⟨j, by rw [hf2]; exact hj⟩
      · left
        refine ⟨x / 7, ?_⟩
        rw [hf1]
        push_cast; omega
      · right
        obtain ⟨j, hj⟩ := hBsurj x (by omega)
        exact ⟨j, by rw [hf2]; exact hj⟩
      · right
        obtain ⟨j, hj⟩ := hBsurj x (by omega)
        exact ⟨j, by rw [hf2]; exact hj⟩
      · right
        obtain ⟨j, hj⟩ := hBsurj x (by omega)
        exact ⟨j, by rw [hf2]; exact hj⟩
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => x % 7 ≠ 2) m = m - (m + 4) / 7 := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 2 <;> simp [hm] <;> omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => x % 7 ≠ 2) n = n + (n + 4) / 6 := by
    intro n
    have hq : (n + (n + 4) / 6) % 7 ≠ 2 := by omega
    have hc : Nat.count (fun x : ℕ => x % 7 ≠ 2) (n + (n + 4) / 6) = n := by
      rw [hcount]
      omega
    have h := Nat.nth_count (p := fun x : ℕ => x % 7 ≠ 2) (n := n + (n + 4) / 6) hq
    rwa [hc] at h
  have hR : ∀ n : ℕ, A047310 (n + 1) = ((n + (n + 4) / 6 : ℕ) : ℤ) := by
    intro n
    set k : ℕ := (n + 4) / 6 with hkdef
    have h1 : 6 * k ≤ n + 4 := by omega
    have h2 : n + 4 < 6 * k + 6 := by omega
    have hfloor : ⌊(((n : ℤ) - 2 : ℚ)) / 6⌋ = (k : ℤ) - 1 := by
      have h1q : (6 : ℚ) * (k : ℚ) ≤ (n : ℚ) + 4 := by exact_mod_cast h1
      have h2q : (n : ℚ) + 4 < (6 : ℚ) * (k : ℚ) + 6 := by exact_mod_cast h2
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    simp only [A047310, A047310.P10678796183830068591.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hfloor]
    push_cast; ring
  intro n
  have hp_eq : (fun x : ℕ => (∃ j : ℕ, F1 j = (x : ℤ)) ∨ ∃ j : ℕ, F2 j = (x : ℤ)) =
      (fun x : ℕ => x % 7 ≠ 2) := funext fun x => propext (hp x)
  have ha : P4460412261128562419.a n = Nat.nth (fun x : ℕ => x % 7 ≠ 2) n := by
    simp only [P4460412261128562419.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
      ← hF1def, ← hF2def, hp_eq]
  rw [ha, hnth n, hR n]
