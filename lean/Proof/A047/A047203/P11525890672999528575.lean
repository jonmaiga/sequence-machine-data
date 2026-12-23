import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[1+lcm(5, n)]` -/
theorem A047203.P11525890672999528575.correct : A047203.P11525890672999528575.Spec := by
  classical
  intro n
  have hf1 : ∀ j : ℕ, P11525890672999528575.f1 j = 1 + Nat.lcm 5 j := by
    intro j
    simp only [P11525890672999528575.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P11525890672999528575.f1 j ≠ x) ↔ x % 5 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h (x - 1)
      rw [hf1]
      have h5 : 5 ∣ x - 1 := by
        have hx0 : (x - 1) % 5 = 0 := by omega
        exact Nat.dvd_of_mod_eq_zero hx0
      have hlcm : Nat.lcm 5 (x - 1) = x - 1 := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd h5 (dvd_refl _)
        · exact Nat.dvd_lcm_right 5 (x - 1)
      rw [hlcm]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 5 ∣ Nat.lcm 5 j := Nat.dvd_lcm_left 5 j
      obtain ⟨t, ht⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P11525890672999528575.f1 j ≠ x) m = m - (m + 3) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 1
      · have hpm : ¬ ∀ j, P11525890672999528575.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P11525890672999528575.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have ha_eq : ∀ k : ℕ, P11525890672999528575.a k =
      Nat.nth (fun x => ∀ j, P11525890672999528575.f1 j ≠ x) k := by
    intro k
    simp only [P11525890672999528575.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hnth : ∀ k : ℕ, Nat.nth (fun x => ∀ j, P11525890672999528575.f1 j ≠ x) k =
      k + (k + 3) / 4 := by
    intro k
    have hpC : ∀ j, P11525890672999528575.f1 j ≠ k + (k + 3) / 4 :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P11525890672999528575.f1 j ≠ x)
        (k + (k + 3) / 4) = k := by
      rw [hcount]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P11525890672999528575.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have key : ∀ n : ℕ, ((n + (n + 3) / 4 : ℕ) : ℤ) =
      SequenceMachineLib.rec ([0, 2, 3, 4, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [SequenceMachineLib.rec_of_lt]
      · have hn5 : 5 ≤ n := by omega
        have hr := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
          (show ([0, 2, 3, 4, 5] : List ℤ).length ≤ n by simpa using hn5)
        rw [hr]
        dsimp only
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
          if_pos (show n - 5 < n by omega)]
        rw [← IH (n - 1) (by omega), ← IH (n - 4) (by omega), ← IH (n - 5) (by omega)]
        omega
  rw [ha_eq n, hnth n]
  have hA : A047203 (n + 1) = A047203.P9378854928714187791.a n := by
    simp [A047203]
  rw [hA]
  exact key n
