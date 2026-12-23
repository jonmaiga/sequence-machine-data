import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-(n-1)%7]` -/
theorem A047306.P7253907473003322223.correct : A047306.P7253907473003322223.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047306.P7253907473003322223.f1 j =
      (j : ℤ) - Int.tmod ((j : ℤ) - 1) 7 := by
    intro j
    simp only [A047306.P7253907473003322223.f1, SequenceMachineLib.memo_apply]
  have htmod_cast : ∀ m : ℕ, Int.tmod (m : ℤ) 7 = ((m % 7 : ℕ) : ℤ) := by
    intro m
    first
      | simpa using (Int.ofNat_tmod m 7).symm
      | simpa using Int.ofNat_tmod m 7
      | simpa using (Int.natCast_tmod m 7).symm
      | simpa using Int.natCast_tmod m 7
      | simp
  have hf_eq : ∀ j : ℕ, 1 ≤ j →
      A047306.P7253907473003322223.f1 j =
        (j : ℤ) - (((j - 1) % 7 : ℕ) : ℤ) := by
    intro j hj
    rw [hf1 j]
    have hcast : (((j - 1 : ℕ)) : ℤ) = (j : ℤ) - 1 := by
      rw [Nat.cast_sub hj]
      simp
    rw [← hcast, htmod_cast (j - 1)]
  have hf0 : A047306.P7253907473003322223.f1 0 = 1 := by
    rw [hf1 0]
    first
      | decide
      | rfl
  have hp_iff : ∀ x : ℕ, (∀ j, A047306.P7253907473003322223.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h x
      have hx1 : 1 ≤ x := by omega
      have hmod : (x - 1) % 7 = 0 := by omega
      rw [hf_eq x hx1, hmod]
      simp
    · intro hx j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hf0] at hj
        omega
      · rw [hf_eq j hjpos] at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count
      (fun x => ∀ j, A047306.P7253907473003322223.f1 j ≠ (x : ℤ)) m =
      m - (m + 5) / 7 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 1
      · have hpm : ¬ ∀ j, A047306.P7253907473003322223.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, A047306.P7253907473003322223.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, A047306.P7253907473003322223.f1 j ≠
      ((n + (n + 5) / 6 : ℕ) : ℤ) :=
    (hp_iff (n + (n + 5) / 6)).mpr (by omega)
  have hcountC : Nat.count
      (fun x => ∀ j, A047306.P7253907473003322223.f1 j ≠ (x : ℤ))
      (n + (n + 5) / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth
      (fun x => ∀ j, A047306.P7253907473003322223.f1 j ≠ (x : ℤ)) n =
      n + (n + 5) / 6 := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, A047306.P7253907473003322223.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha_nat : A047306.P7253907473003322223.a n = n + (n + 5) / 6 := by
    simp only [A047306.P7253907473003322223.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hd1 : 6 * ((n + 5) / 6) ≤ n + 5 := by omega
  have hd2 : n + 5 < 6 * ((n + 5) / 6) + 6 := by omega
  have hd1q : (6 : ℚ) * (((n + 5) / 6 : ℕ) : ℚ) ≤ (n : ℚ) + 5 := by
    exact_mod_cast hd1
  have hd2q : (n : ℚ) + 5 < (6 : ℚ) * (((n + 5) / 6 : ℕ) : ℚ) + 6 := by
    exact_mod_cast hd2
  have hfloor : ⌊((n : ℤ) - 1 : ℚ) / 6⌋ = (((n + 5) / 6 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast]
    constructor <;> linarith
  have hRHS : A047306 (n + 1) = ((n + (n + 5) / 6 : ℕ) : ℤ) := by
    have hA : A047306 (n + 1) =
        A047306.P11163622498851156011.a n := by
      simp [A047306]
    rw [hA]
    simp only [A047306.P11163622498851156011.a, SequenceMachineLib.memo_apply]
    rw [hfloor]
    push_cast
    ring
  rw [ha_nat, hRHS]
