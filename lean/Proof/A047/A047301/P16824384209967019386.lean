import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=1, a(1)=5` -/
theorem A047301.P16824384209967019386.correct : A047301.P16824384209967019386.Spec := by
  classical
  have hf : ∀ j, P16824384209967019386.f1 j = (if j % 2 = 0 then 1 else 5) + 7 * (j / 2) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 2
      · unfold P16824384209967019386.f1
        rw [SequenceMachineLib.rec_of_lt _ _ (show j < ([1, 5] : List ℕ).length from hj)]
        interval_cases j <;> norm_num
      · have hj2 : 2 ≤ j := by omega
        have key : P16824384209967019386.f1 j = 7 + P16824384209967019386.f1 (j - 2) := by
          unfold P16824384209967019386.f1
          rw [SequenceMachineLib.rec_of_le _ _ (show ([1, 5] : List ℕ).length ≤ j from hj2)]
          simp only []
          rw [if_pos (by omega : j - 2 < j)]
        rw [key, ih (j - 2) (by omega)]
        have hmod : (j - 2) % 2 = j % 2 := by omega
        have hdiv : (j - 2) / 2 = j / 2 - 1 := by omega
        rw [hmod, hdiv]
        by_cases hpar : j % 2 = 0
        · simp [hpar]
          omega
        · simp [hpar]
          omega
  have hp : ∀ x : ℕ, (∀ j, P16824384209967019386.f1 j ≠ x) ↔ x % 7 ≠ 1 ∧ x % 7 ≠ 5 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf, if_pos (show (2 * (x / 7)) % 2 = 0 by omega), show (2 * (x / 7)) / 2 = x / 7 by omega]
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf, if_neg (show ¬ (2 * (x / 7) + 1) % 2 = 0 by omega), show (2 * (x / 7) + 1) / 2 = x / 7 by omega]
        omega
    · intro h j hj
      rw [hf j] at hj
      by_cases hpar : j % 2 = 0
      · rw [if_pos hpar] at hj
        have hx1 : x % 7 = 1 := by omega
        exact h.1 hx1
      · rw [if_neg hpar] at hj
        have hx5 : x % 7 = 5 := by omega
        exact h.2 hx5
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) m =
      5 * (m / 7) + m % 7 - (if 2 ≤ m % 7 then 1 else 0) - (if 6 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hpm : ∀ j, P16824384209967019386.f1 j ≠ m
      · rw [if_pos hpm]
        have hmmod : m % 7 ≠ 1 ∧ m % 7 ≠ 5 := (hp m).mp hpm
        split_ifs <;> omega
      · rw [if_neg hpm]
        have hmmod : m % 7 = 1 ∨ m % 7 = 5 := by
          by_contra hcon
          push_neg at hcon
          exact hpm ((hp m).mpr hcon)
        split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P16824384209967019386.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    refine ⟨7 * (B + 1), ?_, by omega⟩
    show ∀ j, P16824384209967019386.f1 j ≠ 7 * (B + 1)
    exact (hp _).mpr ⟨by omega, by omega⟩
  intro n
  have ha : P16824384209967019386.a n =
      Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n := by
    simp only [P16824384209967019386.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hpb : Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n % 7 ≠ 1 ∧
      Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n % 7 ≠ 5 := (hp _).mp hmem
  have hc := Nat.count_nth_of_infinite hinf n
  rw [hcount _] at hc
  have hle : 10 * Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n ≤ 14 * n + 7 := by
    split_ifs at hc <;> omega
  have hlt : 14 * n + 7 < 10 * Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n + 10 := by
    split_ifs at hc <;> omega
  have hnn : (0 : ℚ) ≤ (1 + 7 * (n : ℚ)) / 5 := by positivity
  have hn1 : n + 1 - 1 = n := by omega
  have hR : A047301 (n + 1) = ⌊(1 + 7 * (n : ℚ)) / 5 + 1 / 2⌋ := by
    simp [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.roundAway, hn1, hnn]
  have hfloor : ⌊(1 + 7 * (n : ℚ)) / 5 + 1 / 2⌋ =
      ((Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hleQ : (10 : ℚ) * ((Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n : ℕ) : ℚ) ≤
        14 * (n : ℚ) + 7 := by exact_mod_cast hle
    have hltQ : 14 * (n : ℚ) + 7 <
        10 * ((Nat.nth (fun x => ∀ j, P16824384209967019386.f1 j ≠ x) n : ℕ) : ℚ) + 10 := by
      exact_mod_cast hlt
    push_cast
    constructor <;> linarith
  rw [ha, hR, hfloor]
