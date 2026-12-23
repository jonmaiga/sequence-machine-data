import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=3, a(1)=4` -/
theorem A047269.P4311898408567895238.correct : A047269.P4311898408567895238.Spec := by
  classical
  have hrec : ∀ j, 2 ≤ j → P4311898408567895238.f1 j = P4311898408567895238.f1 (j - 2) + 6 := by
    intro j hj
    unfold P4311898408567895238.f1
    rw [SequenceMachineLib.rec_of_le _ _ (show ([3, 4] : List ℕ).length ≤ j from hj)]
    simp only []
    rw [if_pos (show j - 2 < j by omega)]
  have hf : ∀ k, P4311898408567895238.f1 (2 * k) = 6 * k + 3 ∧ P4311898408567895238.f1 (2 * k + 1) = 6 * k + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · unfold P4311898408567895238.f1
        rw [SequenceMachineLib.rec_of_lt _ _ (show 2 * 0 < ([3, 4] : List ℕ).length by decide)]
        norm_num
      · unfold P4311898408567895238.f1
        rw [SequenceMachineLib.rec_of_lt _ _ (show 2 * 0 + 1 < ([3, 4] : List ℕ).length by decide)]
        norm_num
    | succ k ih =>
      constructor
      · show P4311898408567895238.f1 (2 * (k + 1)) = 6 * (k + 1) + 3
        have hstep := hrec (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [e] at hstep
        rw [hstep, ih.1]
        omega
      · show P4311898408567895238.f1 (2 * (k + 1) + 1) = 6 * (k + 1) + 4
        have hstep := hrec (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        rw [e] at hstep
        rw [hstep, ih.2]
        omega
  have hp : ∀ x : ℕ, (∀ j, P4311898408567895238.f1 j ≠ x) ↔ x % 6 ≠ 3 ∧ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        apply h (2 * (x / 6))
        rw [(hf (x / 6)).1]
        omega
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [(hf (x / 6)).2]
        omega
    · intro h j hj
      have hdecomp : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      obtain ⟨k, hk⟩ := hdecomp
      rcases hk with hk | hk
      · rw [hk, (hf k).1] at hj
        exact h.1 (by omega)
      · rw [hk, (hf k).2] at hj
        exact h.2 (by omega)
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P4311898408567895238.f1 j ≠ x) m = 4 * (m / 6) + min (m % 6) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · have hm6 := (hp m).mp hm
        omega
      · have hm6 : m % 6 = 3 ∨ m % 6 = 4 := by
          by_contra hne
          push_neg at hne
          exact hm ((hp m).mpr hne)
        omega
  have hinf : {x : ℕ | ∀ j, P4311898408567895238.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨6 * (b + 1), ?_, by omega⟩
    show ∀ j, P4311898408567895238.f1 j ≠ 6 * (b + 1)
    apply (hp _).mpr
    refine ⟨by omega, by omega⟩
  intro n
  have ha : P4311898408567895238.a n = Nat.nth (fun x => ∀ j, P4311898408567895238.f1 j ≠ x) n := by
    simp only [P4311898408567895238.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hc := Nat.count_nth_of_infinite hinf n
  rw [hcount _] at hc
  have hmem6 := (hp _).mp hmem
  have hv : Nat.nth (fun x => ∀ j, P4311898408567895238.f1 j ≠ x) n = n + 2 * ((n + 1) / 4) := by omega
  have hR : A047269 (n + 1) = (n : ℤ) + 2 * ⌊(n + 1 : ℚ) / 4⌋ := by
    show A047269.P17480727104788875.a ((n + 1) - 1) = (n : ℤ) + 2 * ⌊(n + 1 : ℚ) / 4⌋
    rw [Nat.add_sub_cancel]
    simp only [A047269.P17480727104788875.a, SequenceMachineLib.memo_apply]
  have hfloor : ⌊(n + 1 : ℚ) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      push_cast
      have hle : ((n + 1) / 4) * 4 ≤ n + 1 := by omega
      exact_mod_cast hle
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      push_cast
      have hlt : n + 1 < (((n + 1) / 4) + 1) * 4 := by omega
      exact_mod_cast hlt
  rw [ha, hv, hR, hfloor]
  push_cast
  ring
