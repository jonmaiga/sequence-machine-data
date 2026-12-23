import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+6]` with `a(0)=4` -/
theorem A047256.P3318277744020798793.correct : A047256.P3318277744020798793.Spec := by
  classical
  have hf : ∀ j, P3318277744020798793.f1 j = 6 * j + 4 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 1
      · unfold P3318277744020798793.f1
        rw [SequenceMachineLib.rec_of_lt _ _ (show j < ([4] : List ℕ).length from hj)]
        interval_cases j <;> norm_num
      · have hj1 : 1 ≤ j := by omega
        have key : P3318277744020798793.f1 j = P3318277744020798793.f1 (j - 1) + 6 := by
          unfold P3318277744020798793.f1
          rw [SequenceMachineLib.rec_of_le _ _ (show ([4] : List ℕ).length ≤ j from hj1)]
          simp only []
          rw [if_pos (by omega : j - 1 < j)]
        rw [key, ih (j - 1) (by omega)]
        omega
  have hp : ∀ x : ℕ, (∀ j, P3318277744020798793.f1 j ≠ x) ↔ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro h hx6
      apply h (x / 6)
      rw [hf (x / 6)]
      omega
    · intro h j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) m = 5 * (m / 6) + min (m % 6) 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · have hm6 : m % 6 ≠ 4 := (hp m).mp hm
        omega
      · have hm6 : m % 6 = 4 := by
          by_contra hne
          exact hm ((hp m).mpr hne)
        omega
  have hinf : {x : ℕ | ∀ j, P3318277744020798793.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨6 * (b + 1), ?_, by omega⟩
    show ∀ j, P3318277744020798793.f1 j ≠ 6 * (b + 1)
    apply (hp _).mpr
    omega
  intro n
  have ha : P3318277744020798793.a n = Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n := by
    simp only [P3318277744020798793.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hmem6 : Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n % 6 ≠ 4 := (hp _).mp hmem
  have hc := Nat.count_nth_of_infinite hinf n
  rw [hcount _] at hc
  have hle : 5 * (Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n + 1) ≤ 6 * (n + 1) := by omega
  have hlt : 6 * (n + 1) < 5 * (Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n + 1) + 5 := by omega
  have hfloor : ⌊((n : ℚ) + 1) / 5⌋ = ((Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n : ℤ) - (n : ℤ)) := by
    rw [Int.floor_eq_iff]
    have h1q : (5 : ℚ) * (((Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n : ℕ) : ℚ) + 1) ≤ 6 * ((n : ℚ) + 1) := by
      exact_mod_cast hle
    have h2q : 6 * ((n : ℚ) + 1) < 5 * (((Nat.nth (fun x => ∀ j, P3318277744020798793.f1 j ≠ x) n : ℕ) : ℚ) + 1) + 5 := by
      exact_mod_cast hlt
    push_cast
    constructor <;> linarith
  have hR : A047256 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 1) / 5⌋ := by
    simp [A047256, A047256.P10615447941484584023.a] <;> ring
  rw [ha, hR, hfloor]
  push_cast
  ring
