import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n²%7+n]+1` -/
theorem A047378.P6545523063642783272.correct : A047378.P6545523063642783272.Spec := by
  classical
  intro n
  have hf1 : ∀ j : ℕ, A047378.P6545523063642783272.f1 j =
      j ^ 2 % 7 + j := by
    intro j
    simp only [A047378.P6545523063642783272.f1,
      SequenceMachineLib.memo_apply]
  have hp : ∀ x : ℕ, (∀ j : ℕ, A047378.P6545523063642783272.f1 j ≠ x) ↔
      x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      have hlt : x % 7 < 7 := Nat.mod_lt _ (by norm_num)
      have hcases : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hcases with h | h | h | h
      · exact hx (7 * (x / 7)) (by
          rw [hf1]
          have hm : (7 * (x / 7)) ^ 2 % 7 = 0 := by
            rw [Nat.pow_mod, show (7 * (x / 7)) % 7 = 0 by omega]
          rw [hm]; omega)
      · exact hx (7 * (x / 7) + 1) (by
          rw [hf1]
          have hm : (7 * (x / 7) + 1) ^ 2 % 7 = 1 := by
            rw [Nat.pow_mod, show (7 * (x / 7) + 1) % 7 = 1 by omega]
          rw [hm]; omega)
      · exact hx (7 * (x / 7) + 3) (by
          rw [hf1]
          have hm : (7 * (x / 7) + 3) ^ 2 % 7 = 2 := by
            rw [Nat.pow_mod, show (7 * (x / 7) + 3) % 7 = 3 by omega]
          rw [hm]; omega)
      · exact hx (7 * (x / 7) + 2) (by
          rw [hf1]
          have hm : (7 * (x / 7) + 2) ^ 2 % 7 = 4 := by
            rw [Nat.pow_mod, show (7 * (x / 7) + 2) % 7 = 2 by omega]
          rw [hm]; omega)
    · intro hx j hj
      rw [hf1] at hj
      have hlt : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
      have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h | h
      · have hm : j ^ 2 % 7 = 0 := by simp [Nat.pow_mod, h]
        omega
      · have hm : j ^ 2 % 7 = 1 := by simp [Nat.pow_mod, h]
        omega
      · have hm : j ^ 2 % 7 = 4 := by simp [Nat.pow_mod, h]
        omega
      · have hm : j ^ 2 % 7 = 2 := by simp [Nat.pow_mod, h]
        omega
      · have hm : j ^ 2 % 7 = 2 := by simp [Nat.pow_mod, h]
        omega
      · have hm : j ^ 2 % 7 = 4 := by simp [Nat.pow_mod, h]
        omega
      · have hm : j ^ 2 % 7 = 1 := by simp [Nat.pow_mod, h]
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047378.P6545523063642783272.f1 j ≠ x) m =
        3 * (m / 7) + (if m % 7 ≤ 1 then 0 else if m % 7 ≤ 3 then 1 else
          if m % 7 = 4 then 2 else 3) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hlt : m % 7 < 7 := Nat.mod_lt _ (by norm_num)
      have hcases : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
          m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h | h <;>
        simp [hp m, h, show (m + 1) % 7 = (m % 7 + 1) % 7 by omega,
          show (m + 1) / 7 = m / 7 + (m % 7) / 6 by omega] <;> omega
  have hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∀ j : ℕ, A047378.P6545523063642783272.f1 j ≠ m := by
    intro k
    exact ⟨7 * k + 1, by omega, (hp (7 * k + 1)).mpr (Or.inl (by omega))⟩
  have hunb_lt : ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      ∀ j : ℕ, A047378.P6545523063642783272.f1 j ≠ m := by
    intro k
    exact ⟨7 * (k + 1) + 1, by omega, (hp (7 * (k + 1) + 1)).mpr (Or.inl (by omega))⟩
  have hunb2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047378.P6545523063642783272.f1 j ≠ m) ∧ k ≤ m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb k
    exact ⟨m, hm2, hm1⟩
  have hunb_lt2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047378.P6545523063642783272.f1 j ≠ m) ∧ k < m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb_lt k
    exact ⟨m, hm2, hm1⟩
  have hinf : Set.Infinite {x : ℕ | ∀ j : ℕ,
      A047378.P6545523063642783272.f1 j ≠ x} := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨7 * (k + 1) + 1, ?_, by omega⟩
    exact (hp (7 * (k + 1) + 1)).mpr (Or.inl (by omega))
  have hnthf : ∀ k : ℕ,
      SequenceMachineLib.nth (fun x : ℕ => ∀ j : ℕ,
        A047378.P6545523063642783272.f1 j ≠ x) k =
        7 * (k / 3) + (if k % 3 = 0 then 1 else if k % 3 = 1 then 3 else 4) := by
    intro k
    set c := 7 * (k / 3) + (if k % 3 = 0 then 1 else if k % 3 = 1 then 3 else 4) with hcdef
    have hcountf : Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047378.P6545523063642783272.f1 j ≠ x) c = k := by
      have hlt : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h | h | h
      · have hc_eq : c = 7 * (k / 3) + 1 := by rw [hcdef]; simp [h]
        have hc7 : c % 7 = 1 := by omega
        have hcdiv : c / 7 = k / 3 := by omega
        rw [hcount c, hc7, hcdiv]
        simp
        omega
      · have hc_eq : c = 7 * (k / 3) + 3 := by rw [hcdef]; simp [h]
        have hc7 : c % 7 = 3 := by omega
        have hcdiv : c / 7 = k / 3 := by omega
        rw [hcount c, hc7, hcdiv]
        simp
        omega
      · have hc_eq : c = 7 * (k / 3) + 4 := by rw [hcdef]; simp [h]
        have hc7 : c % 7 = 4 := by omega
        have hcdiv : c / 7 = k / 3 := by omega
        rw [hcount c, hc7, hcdiv]
        simp
        omega
    have hc_disj : c % 7 = 1 ∨ c % 7 = 3 ∨ c % 7 = 4 := by
      have hlt : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h | h | h
      · have hc_eq : c = 7 * (k / 3) + 1 := by rw [hcdef]; simp [h]
        left; omega
      · have hc_eq : c = 7 * (k / 3) + 3 := by rw [hcdef]; simp [h]
        right; left; omega
      · have hc_eq : c = 7 * (k / 3) + 4 := by rw [hcdef]; simp [h]
        right; right; omega
    have hpf : ∀ j : ℕ, A047378.P6545523063642783272.f1 j ≠ c :=
      (hp c).mpr hc_disj
    have h1 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047378.P6545523063642783272.f1 j ≠ x)
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047378.P6545523063642783272.f1 j ≠ x) c) = c := by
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
  have hb : ∀ k : ℕ, A047378.P13086821730108616353.a k =
      ((7 * (k / 3) + (if k % 3 = 0 then 2 else if k % 3 = 1 then 4 else 5) : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [A047378.P13086821730108616353.a,
        SequenceMachineLib.rec_of_lt]
    · have hk4 : 4 ≤ k := by omega
      have hlen : ([2, 4, 5, 9] : List ℤ).length ≤ k := by
        show 4 ≤ k; omega
      show SequenceMachineLib.rec [2, 4, 5, 9]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k = _
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
      show A047378.P13086821730108616353.a (k - 1) +
        A047378.P13086821730108616353.a (k - 3) -
        A047378.P13086821730108616353.a (k - 4) = _
      rw [ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      push_cast
      split_ifs <;> omega
  simp only [A047378.P6545523063642783272.a, SequenceMachineLib.memo_apply,
    A047378, hnthf n, hb (n + 1 - 1)]
  push_cast
  split_ifs <;> omega
