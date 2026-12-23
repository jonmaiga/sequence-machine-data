import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+5]` with `a(0)=0` -/
theorem A047201.P10392830121101666485.correct : A047201.P10392830121101666485.Spec := by
  classical
  have hf : ∀ j, P10392830121101666485.f1 j = 5 * j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 1
      · unfold P10392830121101666485.f1
        rw [SequenceMachineLib.rec_of_lt _ _ (show j < ([0] : List ℕ).length from hj)]
        interval_cases j <;> norm_num
      · have hj1 : 1 ≤ j := by omega
        have key : P10392830121101666485.f1 j = P10392830121101666485.f1 (j - 1) + 5 := by
          unfold P10392830121101666485.f1
          rw [SequenceMachineLib.rec_of_le _ _ (show ([0] : List ℕ).length ≤ j from hj1)]
          simp only []
          rw [if_pos (by omega : j - 1 < j)]
        rw [key, ih (j - 1) (by omega)]
        omega
  have hp : ∀ x : ℕ, (∀ j, P10392830121101666485.f1 j ≠ x) ↔ x % 5 ≠ 0 := by
    intro x
    constructor
    · intro h hx5
      apply h (x / 5)
      rw [hf (x / 5)]
      omega
    · intro h j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) m + (m + 4) / 5 = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ]
      split_ifs with hm
      · have hm5 : m % 5 ≠ 0 := (hp m).mp hm
        omega
      · have hm5 : m % 5 = 0 := by
          by_contra hne
          exact hm ((hp m).mpr hne)
        omega
  have hinf : {x : ℕ | ∀ j, P10392830121101666485.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨5 * (b + 1) + 1, ?_, by omega⟩
    show ∀ j, P10392830121101666485.f1 j ≠ 5 * (b + 1) + 1
    apply (hp _).mpr
    omega
  intro n
  have ha : P10392830121101666485.a n = Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n := by
    simp only [P10392830121101666485.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hmem5 : Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n % 5 ≠ 0 := (hp _).mp hmem
  have hc := Nat.count_nth_of_infinite hinf n
  have hcount_y := hcount (Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n)
  have hcnt : n + (Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n + 4) / 5 = Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n := by omega
  have hle : 4 * Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n ≤ 5 * n + 4 := by omega
  have hlt : 5 * n < 4 * Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n := by omega
  have hR : A047201 (n + 1) = (n : ℤ) + ⌊(n + 4 : ℚ) / 4⌋ := by
    simp [A047201, A047201.P7922111329250007855.a]
  have hfloor : ⌊(n + 4 : ℚ) / 4⌋ = ((Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n : ℕ) : ℤ) - (n : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1q : (4 : ℚ) * ((Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n : ℕ) : ℚ) ≤ 5 * (n : ℚ) + 4 := by
      exact_mod_cast hle
    have h2q : 5 * (n : ℚ) < 4 * ((Nat.nth (fun x => ∀ j, P10392830121101666485.f1 j ≠ x) n : ℕ) : ℚ) := by
      exact_mod_cast hlt
    push_cast
    constructor <;> linarith
  rw [ha, hR, hfloor]
  ring
