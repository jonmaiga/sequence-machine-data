import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[n²%7+n]-1]` -/
theorem A047313.P9857364406176156344.correct : A047313.P9857364406176156344.Spec := by
  classical
  intro n
  have hf2form : ∀ q r : ℕ, A047313.P9857364406176156344.f2 (7 * q + r) =
      7 * q + (r ^ 2 % 7 + r) := by
    intro q r
    simp only [A047313.P9857364406176156344.f2, SequenceMachineLib.memo_apply]
    have hexp : (7 * q + r) ^ 2 = r ^ 2 + 7 * (7 * q ^ 2 + 2 * q * r) := by ring
    rw [hexp]
    omega
  have hf2mod : ∀ j : ℕ, A047313.P9857364406176156344.f2 j % 7 = 0 ∨
      A047313.P9857364406176156344.f2 j % 7 = 2 ∨
      A047313.P9857364406176156344.f2 j % 7 = 5 ∨
      A047313.P9857364406176156344.f2 j % 7 = 6 := by
    intro j
    have h := hf2form (j / 7) (j % 7)
    have hj : 7 * (j / 7) + j % 7 = j := by omega
    rw [hj] at h
    have hr : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨
        j % 7 = 5 ∨ j % 7 = 6 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr <;> rw [hr] at h <;> omega
  have hp : ∀ x : ℕ, (∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠ x) ↔
      x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push_neg at hcon
      have hxmod : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hxmod with hm | hm | hm | hm
      · exact hx (7 * (x / 7) + 0) (by have h := hf2form (x / 7) 0; omega)
      · exact hx (7 * (x / 7) + 1) (by have h := hf2form (x / 7) 1; omega)
      · exact hx (7 * (x / 7) + 3) (by have h := hf2form (x / 7) 3; omega)
      · exact hx (7 * (x / 7) + 2) (by have h := hf2form (x / 7) 2; omega)
    · intro hx j hj
      have hm := hf2mod j
      rw [hj] at hm
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠ x) m =
        3 * (m / 7) + (if m % 7 ≤ 1 then 0 else if m % 7 ≤ 3 then 1 else
          if m % 7 ≤ 4 then 2 else 3) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp m]
      split_ifs <;> omega
  have hunb1 : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠ m := by
    intro k
    exact ⟨7 * k + 1, by omega, (hp _).mpr (by omega)⟩
  have hunb1_lt : ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      ∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠ m := by
    intro k
    exact ⟨7 * (k + 1) + 1, by omega, (hp _).mpr (by omega)⟩
  have hunb12 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠ m) ∧ k ≤ m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb1 k
    exact ⟨m, hm2, hm1⟩
  have hunb1_lt2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠ m) ∧ k < m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb1_lt k
    exact ⟨m, hm2, hm1⟩
  have hinf1 : Set.Infinite {x : ℕ | ∀ j : ℕ,
      A047313.P9857364406176156344.f2 j ≠ x} := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨7 * (k + 1) + 1, ?_, by omega⟩
    exact (hp _).mpr (by omega)
  have hnth1 : ∀ k : ℕ,
      SequenceMachineLib.nth (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f2 j ≠ x) k =
        7 * (k / 3) + 1 + k % 3 + min (k % 3) 1 := by
    intro k
    have hcountf : Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f2 j ≠ x)
        (7 * (k / 3) + 1 + k % 3 + min (k % 3) 1) = k := by
      rw [hcount]
      have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hr with hr | hr | hr <;> simp [hr] <;> (try split_ifs) <;> omega
    have hpf : ∀ j : ℕ, A047313.P9857364406176156344.f2 j ≠
        (7 * (k / 3) + 1 + k % 3 + min (k % 3) 1) := (hp _).mpr (by
      have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hr with hr | hr | hr <;> simp [hr] <;> omega)
    have h1 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f2 j ≠ x)
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047313.P9857364406176156344.f2 j ≠ x)
          (7 * (k / 3) + 1 + k % 3 + min (k % 3) 1)) =
        7 * (k / 3) + 1 + k % 3 + min (k % 3) 1 := by
      first
        | (apply Nat.nth_count <;> first
            | exact hpf
            | exact hinf1
            | exact hunb1
            | exact hunb12
            | exact hunb1_lt
            | exact hunb1_lt2
            | assumption)
        | (apply Nat.nth_count_of_infinite <;> first
            | exact hpf
            | exact hinf1
            | exact hunb1
            | exact hunb12
            | exact hunb1_lt
            | exact hunb1_lt2
            | assumption)
        | exact Nat.nth_count hunb1 hpf
        | exact Nat.nth_count hinf1 hpf
        | exact Nat.nth_count_of_infinite hunb1 hpf
        | exact Nat.nth_count_of_infinite hinf1 hpf
    rw [SequenceMachineLib.nth_eq]
    rw [hcountf] at h1
    exact h1
  have hf1 : ∀ j : ℕ, A047313.P9857364406176156344.f1 j =
      ((7 * (j / 3) + 1 + j % 3 + min (j % 3) 1 : ℕ) : ℤ) - 1 := by
    intro j
    simp only [A047313.P9857364406176156344.f1,
      SequenceMachineLib.memo_apply, hnth1 j]
  have hp2 : ∀ x : ℕ, (∀ j : ℕ, A047313.P9857364406176156344.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 1 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push_neg at hcon
      have hxmod : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 := by omega
      rcases hxmod with hm | hm | hm
      · exact hx (3 * (x / 7)) (by rw [hf1]; push_cast; omega)
      · exact hx (3 * (x / 7) + 1) (by rw [hf1]; push_cast; omega)
      · exact hx (3 * (x / 7) + 2) (by rw [hf1]; push_cast; omega)
    · intro hx j hj
      rw [hf1 j] at hj
      have hgmod : (7 * (j / 3) + 1 + j % 3 + min (j % 3) 1) % 7 = 1 ∨
          (7 * (j / 3) + 1 + j % 3 + min (j % 3) 1) % 7 = 3 ∨
          (7 * (j / 3) + 1 + j % 3 + min (j % 3) 1) % 7 = 4 := by
        have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hr with hr | hr | hr <;> simp [hr] <;> omega
      omega
  have hcount2 : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f1 j ≠ (x : ℤ)) m =
        4 * (m / 7) + (if m % 7 ≤ 1 then 0 else if m % 7 ≤ 4 then 1 else
          if m % 7 ≤ 5 then 2 else 3) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp2 m]
      split_ifs <;> omega
  have hunb2 : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∀ j : ℕ, A047313.P9857364406176156344.f1 j ≠ (m : ℤ) := by
    intro k
    exact ⟨7 * k + 1, by omega, (hp2 _).mpr (by omega)⟩
  have hunb2_lt : ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      ∀ j : ℕ, A047313.P9857364406176156344.f1 j ≠ (m : ℤ) := by
    intro k
    exact ⟨7 * (k + 1) + 1, by omega, (hp2 _).mpr (by omega)⟩
  have hunb22 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047313.P9857364406176156344.f1 j ≠ (m : ℤ)) ∧ k ≤ m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb2 k
    exact ⟨m, hm2, hm1⟩
  have hunb2_lt2 : ∀ k : ℕ, ∃ m : ℕ,
      (∀ j : ℕ, A047313.P9857364406176156344.f1 j ≠ (m : ℤ)) ∧ k < m := by
    intro k
    obtain ⟨m, hm1, hm2⟩ := hunb2_lt k
    exact ⟨m, hm2, hm1⟩
  have hinf2 : Set.Infinite {x : ℕ | ∀ j : ℕ,
      A047313.P9857364406176156344.f1 j ≠ (x : ℤ)} := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨7 * (k + 1) + 1, ?_, by omega⟩
    exact (hp2 _).mpr (by omega)
  have hnth2 : ∀ k : ℕ,
      SequenceMachineLib.nth (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f1 j ≠ (x : ℤ)) k =
        7 * (k / 4) + 1 + k % 4 + 2 * min (k % 4) 1 := by
    intro k
    have hcountf : Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f1 j ≠ (x : ℤ))
        (7 * (k / 4) + 1 + k % 4 + 2 * min (k % 4) 1) = k := by
      rw [hcount2]
      have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr <;> simp [hr] <;> (try split_ifs) <;> omega
    have hpf : ∀ j : ℕ, A047313.P9857364406176156344.f1 j ≠
        (((7 * (k / 4) + 1 + k % 4 + 2 * min (k % 4) 1 : ℕ)) : ℤ) := (hp2 _).mpr (by
      have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr <;> simp [hr] <;> omega)
    have h1 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047313.P9857364406176156344.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047313.P9857364406176156344.f1 j ≠ (x : ℤ))
          (7 * (k / 4) + 1 + k % 4 + 2 * min (k % 4) 1)) =
        7 * (k / 4) + 1 + k % 4 + 2 * min (k % 4) 1 := by
      first
        | (apply Nat.nth_count <;> first
            | exact hpf
            | exact hinf2
            | exact hunb2
            | exact hunb22
            | exact hunb2_lt
            | exact hunb2_lt2
            | assumption)
        | (apply Nat.nth_count_of_infinite <;> first
            | exact hpf
            | exact hinf2
            | exact hunb2
            | exact hunb22
            | exact hunb2_lt
            | exact hunb2_lt2
            | assumption)
        | exact Nat.nth_count hunb2 hpf
        | exact Nat.nth_count hinf2 hpf
        | exact Nat.nth_count_of_infinite hunb2 hpf
        | exact Nat.nth_count_of_infinite hinf2 hpf
    rw [SequenceMachineLib.nth_eq]
    rw [hcountf] at h1
    exact h1
  have hb : ∀ k : ℕ, A047313.P15827640588781624304.a k =
      ((7 * (k / 4) + 1 + k % 4 + 2 * min (k % 4) 1 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · interval_cases k <;> norm_num [A047313.P15827640588781624304.a,
        SequenceMachineLib.rec_of_lt]
    · have hk5 : 5 ≤ k := by omega
      have hlen : ([1, 4, 5, 6, 8] : List ℤ).length ≤ k := by simpa using hk5
      show SequenceMachineLib.rec [1, 4, 5, 6, 8]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k = _
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
      show A047313.P15827640588781624304.a (k - 1) +
        A047313.P15827640588781624304.a (k - 4) -
        A047313.P15827640588781624304.a (k - 5) = _
      rw [ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
      push_cast
      omega
  simp only [A047313.P9857364406176156344.a, SequenceMachineLib.memo_apply,
    hnth2 n, A047313, hb (n + 1 - 1)]
  push_cast
  omega
