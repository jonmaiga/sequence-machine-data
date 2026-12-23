import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[4*floor(n/3)+n]` -/
theorem A047307.P3488214146521875731.correct : A047307.P3488214146521875731.Spec := by
  intro n
  classical
  have hfloor : ∀ j : ℕ, ⌊(j : ℚ) / 3⌋ = (((j / 3 : ℕ) : ℤ)) := by
    intro j
    rw [Int.floor_eq_iff]
    have hcast : ((((j / 3 : ℕ) : ℤ) : ℚ)) = ((j / 3 : ℕ) : ℚ) := Int.cast_natCast _
    rw [hcast]
    have hdecomp : j = 3 * (j / 3) + j % 3 := by omega
    have hdecompQ : (j : ℚ) = 3 * ((j / 3 : ℕ) : ℚ) + ((j % 3 : ℕ) : ℚ) := by
      exact_mod_cast hdecomp
    have hr : j % 3 < 3 := by omega
    have hrQ : (((j % 3 : ℕ) : ℚ)) < 3 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (((j % 3 : ℕ) : ℚ)) := by exact_mod_cast Nat.zero_le _
    constructor <;> linarith
  have hf1 : ∀ j : ℕ, P3488214146521875731.f1 j =
      7 * (((j / 3 : ℕ) : ℤ)) + (((j % 3 : ℕ) : ℤ)) := by
    intro j
    simp only [P3488214146521875731.f1, SequenceMachineLib.memo_apply]
    rw [hfloor j]
    have hdecomp : j = 3 * (j / 3) + j % 3 := by omega
    have hdecompZ : (j : ℤ) =
        3 * (((j / 3 : ℕ) : ℤ)) + (((j % 3 : ℕ) : ℤ)) := by exact_mod_cast hdecomp
    omega
  have hp_iff : ∀ x : ℕ, (∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) ↔ 3 ≤ x % 7 := by
    intro x
    constructor
    · intro h
      by_contra hx
      have hx' : x % 7 < 3 := by omega
      apply h (3 * (x / 7) + x % 7)
      rw [hf1]
      have hd : (3 * (x / 7) + x % 7) / 3 = x / 7 := by omega
      have hm : (3 * (x / 7) + x % 7) % 3 = x % 7 := by omega
      rw [hd, hm]
      have hdecomp : x = 7 * (x / 7) + x % 7 := by omega
      exact_mod_cast hdecomp.symm
    · intro hx j heq
      rw [hf1 j] at heq
      have heqN : 7 * (j / 3) + j % 3 = x := by exact_mod_cast heq
      have hr : j % 3 < 3 := by omega
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) m =
        4 * (m / 7) + (m % 7 - 3) := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : 3 ≤ m % 7
      · have hpm : ∀ j, P3488214146521875731.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P3488214146521875731.f1 j ≠ (m : ℤ) :=
          fun hp => hm ((hp_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have ha_eq : ∀ k : ℕ, P3488214146521875731.a k =
      Nat.nth (fun x => ∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P3488214146521875731.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hnth : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) k =
        7 * (k / 4) + 3 + k % 4 := by
    intro k
    set q := k / 4 with hqdef
    set s := k % 4 with hsdef
    have hk : k = 4 * q + s := by omega
    have hs : s < 4 := by omega
    have hdiv7 : (7 * q + 3 + s) / 7 = q := by omega
    have hmod7 : (7 * q + 3 + s) % 7 = 3 + s := by omega
    have hpC : (fun x => ∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) (7 * q + 3 + s) :=
      (hp_iff _).mpr (by rw [hmod7]; omega)
    have hcountC :
        Nat.count (fun x => ∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) (7 * q + 3 + s) = k := by
      rw [hcount (7 * q + 3 + s), hdiv7, hmod7]
      omega
    have h := Nat.nth_count
      (p := fun x => ∀ j, P3488214146521875731.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hA : ∀ n : ℕ, A047307 (n + 1) = P8705197779479072649.a n := by
    intro n
    simp [A047307]
  have hR : ∀ n : ℕ, P8705197779479072649.a n =
      (((7 * (n / 4) + 3 + n % 4 : ℕ) : ℤ)) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 5
    · interval_cases n <;>
        norm_num [P8705197779479072649.a, SequenceMachineLib.rec_of_lt]
    · have hn5 : 5 ≤ n := by omega
      have hrec : P8705197779479072649.a n =
          P8705197779479072649.a (n - 1) + P8705197779479072649.a (n - 4) -
            P8705197779479072649.a (n - 5) := by
        simp only [P8705197779479072649.a]
        rw [SequenceMachineLib.rec_of_le ([3, 4, 5, 6, 10] : List ℤ) _ (by simp; omega)]
        dsimp only
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
          if_pos (show n - 5 < n by omega)]
      rw [hrec, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
      push_cast
      omega
  rw [ha_eq n, hnth n, hA n, hR n]
