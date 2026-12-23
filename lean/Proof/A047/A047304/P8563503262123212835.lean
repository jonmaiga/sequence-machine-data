import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+7]` with `a(0)=0` -/
theorem A047304.P8563503262123212835.correct : A047304.P8563503262123212835.Spec := by
  classical
  have hf : ∀ j, P8563503262123212835.f1 j = 7 * j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 1
      · unfold P8563503262123212835.f1
        rw [SequenceMachineLib.rec_of_lt _ _ (show j < ([0] : List ℕ).length from hj)]
        interval_cases j <;> norm_num
      · have hj1 : 1 ≤ j := by omega
        have key : P8563503262123212835.f1 j = P8563503262123212835.f1 (j - 1) + 7 := by
          unfold P8563503262123212835.f1
          rw [SequenceMachineLib.rec_of_le _ _ (show ([0] : List ℕ).length ≤ j from hj1)]
          simp only []
          rw [if_pos (by omega : j - 1 < j)]
        rw [key, ih (j - 1) (by omega)]
        omega
  have hp : ∀ x : ℕ, (∀ j, P8563503262123212835.f1 j ≠ x) ↔ x % 7 ≠ 0 := by
    intro x
    constructor
    · intro h hx7
      apply h (x / 7)
      rw [hf (x / 7)]
      omega
    · intro h j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) m + m / 7 + (if m % 7 = 0 then 0 else 1) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ]
      by_cases hm0 : m % 7 = 0
      · have hnp : ¬ (∀ j, P8563503262123212835.f1 j ≠ m) := by
          intro h
          exact (hp m).mp h hm0
        rw [if_pos hm0] at ih
        rw [if_neg hnp]
        split_ifs with hm1 <;> omega
      · have hpm : ∀ j, P8563503262123212835.f1 j ≠ m := (hp m).mpr hm0
        rw [if_neg hm0] at ih
        rw [if_pos hpm]
        split_ifs with hm1 <;> omega
  have hinf : {x : ℕ | ∀ j, P8563503262123212835.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨7 * (b + 1) + 1, ?_, by omega⟩
    show ∀ j, P8563503262123212835.f1 j ≠ 7 * (b + 1) + 1
    apply (hp _).mpr
    omega
  intro n
  have ha : P8563503262123212835.a n = Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n := by
    simp only [P8563503262123212835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hmem7 : Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n % 7 ≠ 0 := (hp _).mp hmem
  have hc := Nat.count_nth_of_infinite hinf n
  have hcountN := hcount (Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n)
  rw [hc] at hcountN
  have hifN : (if Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n % 7 = 0 then (0 : ℕ) else 1) = 1 := if_neg hmem7
  rw [hifN] at hcountN
  have hle : 6 * (Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n / 7 + 1) ≤ n + 6 := by omega
  have hlt : n + 6 < 6 * (Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n / 7 + 2) := by omega
  have hfloor : ⌊((n : ℚ) + 6) / 6⌋ = ((Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n / 7 : ℕ) : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    have hleq : (6 : ℚ) * (((Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n / 7 : ℕ) : ℚ) + 1) ≤ (n : ℚ) + 6 := by
      exact_mod_cast hle
    have hltq : (n : ℚ) + 6 < (6 : ℚ) * (((Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n / 7 : ℕ) : ℚ) + 2) := by
      exact_mod_cast hlt
    constructor <;> linarith [hleq, hltq]
  have hR : A047304 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 6) / 6⌋ := by
    simp [A047304, A047304.P14150596688592635380.a]
  rw [ha, hR, hfloor]
  have hz : (Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n : ℤ) = (n : ℤ) + ((Nat.nth (fun x => ∀ j, P8563503262123212835.f1 j ≠ x) n / 7 : ℕ) : ℤ) + 1 := by
    exact_mod_cast hcountN.symm
  linarith [hz]
