import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2+lcm(6, n)]` -/
theorem A047252.P2811818723751311562.correct : A047252.P2811818723751311562.Spec := by
  classical
  intro n
  have hf : ∀ j, P2811818723751311562.f1 j = 2 + Nat.lcm 6 j := by
    intro j
    simp [P2811818723751311562.f1]
  have hiff : ∀ x : ℕ, (∀ j, P2811818723751311562.f1 j ≠ x) ↔ x % 6 ≠ 2 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x - 2)
      have hdvd : 6 ∣ x - 2 := ⟨(x - 2) / 6, by omega⟩
      have hlcm : Nat.lcm 6 (x - 2) = x - 2 :=
        Nat.dvd_antisymm (Nat.lcm_dvd hdvd dvd_rfl) (Nat.dvd_lcm_right 6 (x - 2))
      rw [hf (x - 2), hlcm]
      omega
    · intro hx j hj
      rw [hf j] at hj
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_left 6 j
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P2811818723751311562.f1 j ≠ x) m = m - (m + 3) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 2
      · have hp : ¬ (∀ j, P2811818723751311562.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P2811818723751311562.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P2811818723751311562.f1 j ≠ (n + (n + 3) / 5) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P2811818723751311562.f1 j ≠ x) (n + (n + 3) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P2811818723751311562.f1 j ≠ x) n = n + (n + 3) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P2811818723751311562.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P2811818723751311562.a n = n + (n + 3) / 5 := by
    simp only [P2811818723751311562.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hb : ∀ k, A047252.P1494296195459283499.a k = ((k + (k + 3) / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [A047252.P1494296195459283499.a, SequenceMachineLib.rec_of_lt]
      · have h6 : 6 ≤ k := by omega
        have hlen : ([0, 1, 3, 4, 5, 6] : List ℤ).length ≤ k := by simpa using h6
        have hkrec : A047252.P1494296195459283499.a k =
            A047252.P1494296195459283499.a (k - 1) + A047252.P1494296195459283499.a (k - 5) -
              A047252.P1494296195459283499.a (k - 6) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hlen
          unfold A047252.P1494296195459283499.a
          rw [h]
          simp [show k - 1 < k by omega, show k - 5 < k by omega, show k - 6 < k by omega]
        rw [hkrec, ih (k - 1) (by omega), ih (k - 5) (by omega), ih (k - 6) (by omega)]
        push_cast
        omega
  have hfinal : A047252 (n + 1) = ((n + (n + 3) / 5 : ℕ) : ℤ) := hb n
  rw [ha, hfinal]
