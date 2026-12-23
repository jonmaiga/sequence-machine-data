import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-(n-2)%5]` -/
theorem A047207.P6998685527382427375.correct : A047207.P6998685527382427375.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047207.P6998685527382427375.f1 j =
      (j : ℤ) - Int.tmod ((j : ℤ) - 2) 5 := by
    intro j
    simp only [A047207.P6998685527382427375.f1, SequenceMachineLib.memo_apply]
  have htmod_cast : ∀ m : ℕ, Int.tmod (m : ℤ) 5 = ((m % 5 : ℕ) : ℤ) := by
    intro m
    first
      | simpa using (Int.ofNat_tmod m 5).symm
      | simpa using Int.ofNat_tmod m 5
      | simpa using (Int.natCast_tmod m 5).symm
      | simpa using Int.natCast_tmod m 5
      | simp
  have hf_eq : ∀ j : ℕ, 2 ≤ j →
      A047207.P6998685527382427375.f1 j =
        (j : ℤ) - (((j - 2) % 5 : ℕ) : ℤ) := by
    intro j hj
    rw [hf1 j]
    have hcast : (((j - 2 : ℕ)) : ℤ) = (j : ℤ) - 2 := by
      rw [Nat.cast_sub hj]
      simp
    rw [← hcast, htmod_cast (j - 2)]
  have h_f0 : A047207.P6998685527382427375.f1 0 = 2 := by
    rw [hf1 0]
    first
      | decide
      | rfl
  have h_f1v : A047207.P6998685527382427375.f1 1 = 2 := by
    rw [hf1 1]
    first
      | decide
      | rfl
  have hp_iff : ∀ x : ℕ, (∀ j, A047207.P6998685527382427375.f1 j ≠ (x : ℤ)) ↔
      x % 5 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      apply h x
      have hx2 : 2 ≤ x := by omega
      have hmod : (x - 2) % 5 = 0 := by omega
      rw [hf_eq x hx2, hmod]
      simp
    · intro hx j hj
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · rw [h_f0] at hj
        omega
      · rw [h_f1v] at hj
        omega
      · rw [hf_eq j hj2] at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count
      (fun x => ∀ j, A047207.P6998685527382427375.f1 j ≠ (x : ℤ)) m =
      m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 2
      · have hpm : ¬ ∀ j, A047207.P6998685527382427375.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, A047207.P6998685527382427375.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, A047207.P6998685527382427375.f1 j ≠
      ((n + (n + 2) / 4 : ℕ) : ℤ) :=
    (hp_iff (n + (n + 2) / 4)).mpr (by omega)
  have hcountC : Nat.count
      (fun x => ∀ j, A047207.P6998685527382427375.f1 j ≠ (x : ℤ))
      (n + (n + 2) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth
      (fun x => ∀ j, A047207.P6998685527382427375.f1 j ≠ (x : ℤ)) n =
      n + (n + 2) / 4 := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, A047207.P6998685527382427375.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha_nat : A047207.P6998685527382427375.a n = n + (n + 2) / 4 := by
    simp only [A047207.P6998685527382427375.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hAgen : ∀ k : ℕ, A047207 (k + 1) =
      A047207.P5182596554560112218.a k := by
    intro k
    first
      | rfl
      | simp only [A047207, Nat.add_sub_cancel]
  have hRseq : ∀ m : ℕ, A047207.P5182596554560112218.a m =
      ((m + (m + 2) / 4 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm5 : m < 5
      · have hlen : m < ([0, 1, 3, 4, 5] : List ℤ).length := by
          simpa using hm5
        simp only [A047207.P5182596554560112218.a]
        rw [SequenceMachineLib.rec_of_lt _ _ hlen]
        interval_cases m <;> first | rfl | norm_num | simp
      · have hm5' : 5 ≤ m := by omega
        have hle : ([0, 1, 3, 4, 5] : List ℤ).length ≤ m := by
          simpa using hm5'
        have hstep : A047207.P5182596554560112218.a m =
            A047207.P5182596554560112218.a (m - 1) +
            A047207.P5182596554560112218.a (m - 4) -
            A047207.P5182596554560112218.a (m - 5) := by
          simp only [A047207.P5182596554560112218.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          dsimp only
          rw [if_pos (show m - 1 < m by omega),
            if_pos (show m - 4 < m by omega),
            if_pos (show m - 5 < m by omega)]
        rw [hstep, IH (m - 1) (by omega), IH (m - 4) (by omega),
          IH (m - 5) (by omega)]
        omega
  rw [ha_nat, hAgen n, hRseq n]
