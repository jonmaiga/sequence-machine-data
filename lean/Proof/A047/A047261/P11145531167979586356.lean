import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*n-n²%3]` -/
theorem A047261.P11145531167979586356.correct : A047261.P11145531167979586356.Spec := by
  classical
  intro n
  have hf1 : ∀ j : ℕ, A047261.P11145531167979586356.f1 j =
      2 * (j : ℤ) - (((j ^ 2 % 3 : ℕ)) : ℤ) := by
    intro j
    simp only [A047261.P11145531167979586356.f1, SequenceMachineLib.memo_apply]
  have hfA : ∀ q : ℕ, A047261.P11145531167979586356.f1 (3 * q) =
      6 * (q : ℤ) := by
    intro q
    have hsq : (3 * q) ^ 2 % 3 = 0 := by
      have e : (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
      rw [e]
      omega
    rw [hf1, hsq]
    push_cast
    ring
  have hfB : ∀ q : ℕ, A047261.P11145531167979586356.f1 (3 * q + 1) =
      6 * (q : ℤ) + 1 := by
    intro q
    have hsq : (3 * q + 1) ^ 2 % 3 = 1 := by
      have e : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
      rw [e]
      omega
    rw [hf1, hsq]
    push_cast
    ring
  have hfC : ∀ q : ℕ, A047261.P11145531167979586356.f1 (3 * q + 2) =
      6 * (q : ℤ) + 3 := by
    intro q
    have hsq : (3 * q + 2) ^ 2 % 3 = 1 := by
      have e : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
      rw [e]
      omega
    rw [hf1, hsq]
    push_cast
    ring
  have hp : ∀ x : ℕ, (∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 2 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      have hcases : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 3 := by omega
      rcases hcases with h | h | h
      · exact hx (3 * (x / 6)) (by rw [hfA]; push_cast; omega)
      · exact hx (3 * (x / 6) + 1) (by rw [hfB]; push_cast; omega)
      · exact hx (3 * (x / 6) + 2) (by rw [hfC]; push_cast; omega)
    · intro hx j hj
      have hdecomp : ∃ q : ℕ, j = 3 * q ∨ j = 3 * q + 1 ∨ j = 3 * q + 2 :=
        ⟨j / 3, by omega⟩
      obtain ⟨q, hq | hq | hq⟩ := hdecomp
      · rw [hq, hfA] at hj
        omega
      · rw [hq, hfB] at hj
        omega
      · rw [hq, hfC] at hj
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠ (x : ℤ)) m =
        3 * (m / 6) + (m % 6 - 1) / 2 := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp m]
      by_cases hbnds : m % 6 = 2 ∨ m % 6 = 4 ∨ m % 6 = 5 <;> simp [hbnds] <;> omega
  have hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠ (m : ℤ) := by
    intro k
    exact ⟨6 * k + 2, by omega, (hp (6 * k + 2)).mpr (by omega)⟩
  have hunb_lt : ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      ∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠ (m : ℤ) := by
    intro k
    exact ⟨6 * (k + 1) + 2, by omega, (hp (6 * (k + 1) + 2)).mpr (by omega)⟩
  have hunb2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠ (m : ℤ)) ∧ k ≤ m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb k
    exact ⟨m, hm2, hm1⟩
  have hunb_lt2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠ (m : ℤ)) ∧ k < m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb_lt k
    exact ⟨m, hm2, hm1⟩
  have hinf : Set.Infinite {x : ℕ | ∀ j : ℕ,
      A047261.P11145531167979586356.f1 j ≠ (x : ℤ)} := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨6 * (k + 1) + 2, ?_, by omega⟩
    exact (hp (6 * (k + 1) + 2)).mpr (by omega)
  have hnthf : ∀ k : ℕ,
      SequenceMachineLib.nth (fun x : ℕ => ∀ j : ℕ,
        A047261.P11145531167979586356.f1 j ≠ (x : ℤ)) k =
        2 * k + 2 - (k % 3) / 2 := by
    intro k
    have hcountf : Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047261.P11145531167979586356.f1 j ≠ (x : ℤ))
        (2 * k + 2 - (k % 3) / 2) = k := by
      rw [hcount]
      have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · have hd : (k % 3) / 2 = 0 := by omega
        rw [hd]
        obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 3 * q := ⟨k / 3, by omega⟩
        rw [hq]
        omega
      · have hd : (k % 3) / 2 = 0 := by omega
        rw [hd]
        obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 3 * q + 1 := ⟨k / 3, by omega⟩
        rw [hq]
        omega
      · have hd : (k % 3) / 2 = 1 := by omega
        rw [hd]
        obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 3 * q + 2 := ⟨k / 3, by omega⟩
        rw [hq]
        omega
    have hpf : ∀ j : ℕ, A047261.P11145531167979586356.f1 j ≠
        (((2 * k + 2 - (k % 3) / 2 : ℕ)) : ℤ) := by
      have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 3 * q := ⟨k / 3, by omega⟩
        have hm : ((3 * q) % 3) / 2 = 0 := by
          have h1 : (3 * q) % 3 = 0 := by omega
          omega
        have hexp : 2 * k + 2 - (k % 3) / 2 = 6 * q + 2 := by
          rw [hq, hm]
          omega
        rw [hexp]
        exact (hp (6 * q + 2)).mpr (by omega)
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 3 * q + 1 := ⟨k / 3, by omega⟩
        have hm : ((3 * q + 1) % 3) / 2 = 0 := by
          have h1 : (3 * q + 1) % 3 = 1 := by omega
          omega
        have hexp : 2 * k + 2 - (k % 3) / 2 = 6 * q + 4 := by
          rw [hq, hm]
          omega
        rw [hexp]
        exact (hp (6 * q + 4)).mpr (by omega)
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, k = 3 * q + 2 := ⟨k / 3, by omega⟩
        have hm : ((3 * q + 2) % 3) / 2 = 1 := by
          have h1 : (3 * q + 2) % 3 = 2 := by omega
          omega
        have hexp : 2 * k + 2 - (k % 3) / 2 = 6 * q + 5 := by
          rw [hq, hm]
          omega
        rw [hexp]
        exact (hp (6 * q + 5)).mpr (by omega)
    have h1 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047261.P11145531167979586356.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047261.P11145531167979586356.f1 j ≠ (x : ℤ))
          (2 * k + 2 - (k % 3) / 2)) =
        2 * k + 2 - (k % 3) / 2 := by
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
  have hb : ∀ k : ℕ, A047261.P2974273248751901373.a k =
      ((2 * k + 2 - (k % 3) / 2 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [A047261.P2974273248751901373.a,
        SequenceMachineLib.rec_of_lt]
    · have hk4 : 4 ≤ k := by omega
      have hlen : ([2, 4, 5, 8] : List ℤ).length ≤ k := by simp; omega
      show SequenceMachineLib.rec [2, 4, 5, 8]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k = _
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
      show A047261.P2974273248751901373.a (k - 1) +
        A047261.P2974273248751901373.a (k - 3) -
        A047261.P2974273248751901373.a (k - 4) = _
      rw [ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      push_cast
      omega
  simp only [A047261.P11145531167979586356.a, SequenceMachineLib.memo_apply,
    A047261, hnthf n, hb (n + 1 - 1)] <;> push_cast <;> omega
