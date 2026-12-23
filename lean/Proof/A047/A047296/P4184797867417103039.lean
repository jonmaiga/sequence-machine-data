import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n-n²%7]` -/
theorem A047296.P4184797867417103039.correct : A047296.P4184797867417103039.Spec := by
  classical
  intro n
  have hf1 : ∀ j : ℕ, A047296.P4184797867417103039.f1 j =
      (j : ℤ) - ((j ^ 2 % 7 : ℕ) : ℤ) := by
    intro j
    simp only [A047296.P4184797867417103039.f1, SequenceMachineLib.memo_apply]
  have hp : ∀ x : ℕ, (∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 5 := by omega
      rcases hcases with h | h | h | h
      · exact hx (7 * (x / 7)) (by
          rw [hf1]
          have hm : (7 * (x / 7)) % 7 = 0 := by omega
          have hs : (7 * (x / 7)) ^ 2 % 7 = 0 := by rw [Nat.pow_mod, hm]
          rw [hs]; push_cast; omega)
      · exact hx (7 * (x / 7) + 3) (by
          rw [hf1]
          have hm : (7 * (x / 7) + 3) % 7 = 3 := by omega
          have hs : (7 * (x / 7) + 3) ^ 2 % 7 = 2 := by rw [Nat.pow_mod, hm]
          rw [hs]; push_cast; omega)
      · exact hx (7 * (x / 7) + 4) (by
          rw [hf1]
          have hm : (7 * (x / 7) + 4) % 7 = 4 := by omega
          have hs : (7 * (x / 7) + 4) ^ 2 % 7 = 2 := by rw [Nat.pow_mod, hm]
          rw [hs]; push_cast; omega)
      · exact hx (7 * (x / 7) + 6) (by
          rw [hf1]
          have hm : (7 * (x / 7) + 6) % 7 = 6 := by omega
          have hs : (7 * (x / 7) + 6) ^ 2 % 7 = 1 := by rw [Nat.pow_mod, hm]
          rw [hs]; push_cast; omega)
    · intro hx j hj
      rw [hf1] at hj
      have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h | h <;>
        rw [Nat.pow_mod, h] at hj <;> norm_num at hj <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠ (x : ℤ)) m =
        3 * (m / 7) + ((m % 7 - 3) - (m % 7 - 5)) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp m]
      by_cases hbnds : m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 6 <;> simp [hbnds] <;> omega
  have hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠ (m : ℤ) := by
    intro k
    exact ⟨7 * k + 3, by omega, (hp (7 * k + 3)).mpr (Or.inl (by omega))⟩
  have hunb_lt : ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      ∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠ (m : ℤ) := by
    intro k
    exact ⟨7 * (k + 1) + 3, by omega, (hp (7 * (k + 1) + 3)).mpr (Or.inl (by omega))⟩
  have hunb2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠ (m : ℤ)) ∧ k ≤ m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb k
    exact ⟨m, hm2, hm1⟩
  have hunb_lt2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠ (m : ℤ)) ∧ k < m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb_lt k
    exact ⟨m, hm2, hm1⟩
  have hinf : Set.Infinite {x : ℕ | ∀ j : ℕ,
      A047296.P4184797867417103039.f1 j ≠ (x : ℤ)} := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨7 * (k + 1) + 3, ?_, by omega⟩
    exact (hp (7 * (k + 1) + 3)).mpr (Or.inl (by omega))
  have hnthf : ∀ k : ℕ,
      SequenceMachineLib.nth (fun x : ℕ => ∀ j : ℕ,
        A047296.P4184797867417103039.f1 j ≠ (x : ℤ)) k =
        7 * (k / 3) + 3 + (k % 3) + (k % 3) / 2 := by
    intro k
    have hcountf : Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047296.P4184797867417103039.f1 j ≠ (x : ℤ))
        (7 * (k / 3) + 3 + (k % 3) + (k % 3) / 2) = k := by
      rw [hcount]
      omega
    have hpf : ∀ j : ℕ, A047296.P4184797867417103039.f1 j ≠
        (((7 * (k / 3) + 3 + (k % 3) + (k % 3) / 2 : ℕ)) : ℤ) := by
      have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · exact (hp _).mpr (Or.inl (by omega))
      · exact (hp _).mpr (Or.inr (Or.inl (by omega)))
      · exact (hp _).mpr (Or.inr (Or.inr (by omega)))
    have h1 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047296.P4184797867417103039.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047296.P4184797867417103039.f1 j ≠ (x : ℤ))
          (7 * (k / 3) + 3 + (k % 3) + (k % 3) / 2)) =
        7 * (k / 3) + 3 + (k % 3) + (k % 3) / 2 := by
      first
        | (apply Nat.nth_count <;> first
            | exact hpf
            | exact hinf
            | exact hunb
            | exact hunb2
            | exact hunb_lt
            | exact hunb_lt2
            | assumption)
        | (apply Nat.nth_count_of_infinite <;> first
            | exact hpf
            | exact hinf
            | exact hunb
            | exact hunb2
            | exact hunb_lt
            | exact hunb_lt2
            | assumption)
        | exact Nat.nth_count hunb hpf
        | exact Nat.nth_count hinf hpf
        | exact Nat.nth_count_of_infinite hunb hpf
        | exact Nat.nth_count_of_infinite hinf hpf
    rw [SequenceMachineLib.nth_eq]
    rw [hcountf] at h1
    exact h1
  have hb : ∀ k : ℕ, A047296.P14236419836244817206.a k =
      ((7 * (k / 3) + 3 + (k % 3) + (k % 3) / 2 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [A047296.P14236419836244817206.a,
        SequenceMachineLib.rec_of_lt]
    · have hk4 : 4 ≤ k := by omega
      have hlen : ([3, 4, 6, 10] : List ℤ).length ≤ k := by simp; omega
      show SequenceMachineLib.rec [3, 4, 6, 10]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k = _
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
      show A047296.P14236419836244817206.a (k - 1) +
        A047296.P14236419836244817206.a (k - 3) -
        A047296.P14236419836244817206.a (k - 4) = _
      rw [ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      push_cast
      omega
  simp only [A047296.P4184797867417103039.a, SequenceMachineLib.memo_apply,
    A047296, hnthf n, hb (n + 1 - 1)]
  push_cast
  omega
