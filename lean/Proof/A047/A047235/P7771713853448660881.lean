import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*comp[lcm(3, n)]` -/
theorem A047235.P7771713853448660881.correct : A047235.P7771713853448660881.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P7771713853448660881.f1 j = Nat.lcm 3 j := by
    intro j
    simp only [P7771713853448660881.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P7771713853448660881.f1 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1]
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd
        · exact Nat.dvd_of_mod_eq_zero hx
        · exact dvd_refl x
      · exact Nat.dvd_lcm_right 3 x
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 3 ∣ Nat.lcm 3 j := Nat.dvd_lcm_left 3 j
      rw [hj] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
  have ha_eq : ∀ k : ℕ, P7771713853448660881.a k =
      2 * Nat.nth (fun x => ∀ j, P7771713853448660881.f1 j ≠ x) k := by
    intro k
    simp only [P7771713853448660881.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P7771713853448660881.f1 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 3 = 0
      · have hpm : ¬ ∀ j, P7771713853448660881.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P7771713853448660881.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P7771713853448660881.f1 j ≠ n + 1 + n / 2 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P7771713853448660881.f1 j ≠ x)
      (n + 1 + n / 2) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P7771713853448660881.f1 j ≠ x) n =
      n + 1 + n / 2 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P7771713853448660881.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hb : ∀ k : ℕ, A047235.P5560758299185322021.a k =
      ((2 * (k + 1 + k / 2) : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k = 0
      · subst hk
        have h0 := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
          (fun n a => (6 * n : ℤ) - a (n - 1)) (n := 0) (by simp)
        show SequenceMachineLib.rec ([2] : List ℤ)
          (fun n a => (6 * n : ℤ) - a (n - 1)) 0 = _
        rw [h0]
        simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have hrec : A047235.P5560758299185322021.a k =
            6 * (k : ℤ) - A047235.P5560758299185322021.a (k - 1) := by
          have h := SequenceMachineLib.rec_of_le ([2] : List ℤ)
            (fun n a => (6 * n : ℤ) - a (n - 1)) (n := k) (by exact hkpos)
          show SequenceMachineLib.rec ([2] : List ℤ)
              (fun n a => (6 * n : ℤ) - a (n - 1)) k =
            6 * (k : ℤ) - SequenceMachineLib.rec ([2] : List ℤ)
              (fun n a => (6 * n : ℤ) - a (n - 1)) (k - 1)
          rw [h]
          simp only [if_pos (show k - 1 < k by omega)]
        rw [hrec, IH (k - 1) (by omega)]
        have hnat : 2 * ((k - 1) + 1 + (k - 1) / 2) + 2 * (k + 1 + k / 2) = 6 * k := by
          omega
        have hcast : ((2 * ((k - 1) + 1 + (k - 1) / 2) : ℕ) : ℤ) +
            ((2 * (k + 1 + k / 2) : ℕ) : ℤ) = 6 * (k : ℤ) := by
          exact_mod_cast hnat
        omega
  rw [ha_eq n, hnth]
  have hspec : A047235 (n + 1) =
      A047235.P5560758299185322021.a n := by
    simp [A047235]
  rw [hspec, hb n]
