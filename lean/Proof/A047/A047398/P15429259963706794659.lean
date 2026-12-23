import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(3, n+1)-n]+n` -/
theorem A047398.P15429259963706794659.correct : A047398.P15429259963706794659.Spec := by
  intro n
  have h3prime : Nat.Prime 3 := by norm_num
  have hlcm_not : ∀ m : ℕ, ¬ 3 ∣ m → Nat.lcm 3 m = 3 * m := by
    intro m hm
    have hgcd : Nat.gcd 3 m = 1 := by
      rcases (Nat.dvd_prime h3prime).mp (Nat.gcd_dvd_left 3 m) with h | h
      · exact h
      · exfalso
        have hdvd := Nat.gcd_dvd_right 3 m
        rw [h] at hdvd
        exact hm hdvd
    have h := Nat.gcd_mul_lcm 3 m
    rw [hgcd] at h
    simp only [Nat.one_mul] at h
    exact h
  have hlcm_dvd : ∀ m : ℕ, 3 ∣ m → Nat.lcm 3 m = m := by
    intro m hm
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact hm
      · exact dvd_rfl
    · exact Nat.dvd_lcm_right 3 m
  have hf0 : ∀ k : ℕ, P15429259963706794659.f1 (3 * k) = 6 * (k : ℤ) + 3 := by
    intro k
    simp only [P15429259963706794659.f1, SequenceMachineLib.memo_apply]
    have hndvd : ¬ 3 ∣ (3 * k + 1) := by
      rintro ⟨a, ha⟩
      omega
    rw [hlcm_not _ hndvd]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P15429259963706794659.f1 (3 * k + 1) = 6 * (k : ℤ) + 5 := by
    intro k
    simp only [P15429259963706794659.f1, SequenceMachineLib.memo_apply]
    have heq : 3 * k + 1 + 1 = 3 * k + 2 := by ring
    rw [heq]
    have hndvd : ¬ 3 ∣ (3 * k + 2) := by
      rintro ⟨a, ha⟩
      omega
    rw [hlcm_not _ hndvd]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P15429259963706794659.f1 (3 * k + 2) = 1 := by
    intro k
    simp only [P15429259963706794659.f1, SequenceMachineLib.memo_apply]
    have heq : 3 * k + 2 + 1 = 3 * k + 3 := by ring
    rw [heq]
    have hdvd : 3 ∣ (3 * k + 3) := ⟨k + 1, by ring⟩
    rw [hlcm_dvd _ hdvd]
    push_cast
    ring
  have hdecomp : ∀ x : ℕ, (∃ t, x = 3 * t) ∨ (∃ t, x = 3 * t + 1) ∨ (∃ t, x = 3 * t + 2) := by
    intro x
    have hlt : x % 3 < 3 := Nat.mod_lt x (by norm_num)
    have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hcases with h | h | h
    · left
      exact ⟨x / 3, by omega⟩
    · right
      left
      exact ⟨x / 3, by omega⟩
    · right
      right
      exact ⟨x / 3, by omega⟩
  have hpA : ∀ m : ℕ, (fun j => j % 3 ≠ 2) (3 * m) := by
    intro m
    show (3 * m) % 3 ≠ 2
    omega
  have hpB : ∀ m : ℕ, (fun j => j % 3 ≠ 2) (3 * m + 1) := by
    intro m
    show (3 * m + 1) % 3 ≠ 2
    omega
  have hpC : ∀ m : ℕ, ¬ (fun j => j % 3 ≠ 2) (3 * m + 2) := by
    intro m
    show ¬ ((3 * m + 2) % 3 ≠ 2)
    omega
  have hP : ∀ j : ℕ, (∀ l < j, P15429259963706794659.f1 l < P15429259963706794659.f1 j) ↔ j % 3 ≠ 2 := by
    intro j
    rcases hdecomp j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · constructor
      · intro _
        omega
      · intro _ l hl
        rw [hf0 k]
        rcases hdecomp l with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [hf0 t]
          omega
        · rw [hf1 t]
          omega
        · rw [hf2 t]
          omega
    · constructor
      · intro _
        omega
      · intro _ l hl
        rw [hf1 k]
        rcases hdecomp l with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [hf0 t]
          omega
        · rw [hf1 t]
          omega
        · rw [hf2 t]
          omega
    · constructor
      · intro hjlt
        exfalso
        have hlt := hjlt 0 (by omega)
        have h0 : P15429259963706794659.f1 0 = 3 := by
          have htmp := hf0 0
          simpa using htmp
        rw [hf2 k, h0] at hlt
        omega
      · intro hne
        exfalso
        apply hne
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => j % 3 ≠ 2) (3 * m) = 2 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have step1 : Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) = 2 * m + 1 := by
        rw [Nat.count_succ]
        simp [ih, hpA m]
      have step2 : Nat.count (fun j => j % 3 ≠ 2) (3 * m + 2) = 2 * m + 2 := by
        have heq : 3 * m + 2 = (3 * m + 1) + 1 := by ring
        rw [heq, Nat.count_succ]
        simp [step1, hpB m]
      have heq : 3 * (m + 1) = (3 * m + 2) + 1 := by ring
      rw [heq, Nat.count_succ]
      simp [step2, hpC m]
      omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) = 2 * m + 1 := by
    intro m
    rw [Nat.count_succ]
    simp [hcount m, hpA m]
  have hnth_evenQ : ∀ m : ℕ, Nat.nth (fun j => j % 3 ≠ 2) (2 * m) = 3 * m := by
    intro m
    have h : Nat.nth (fun j => j % 3 ≠ 2) (Nat.count (fun j => j % 3 ≠ 2) (3 * m)) = 3 * m := Nat.nth_count (hpA m)
    rw [hcount m] at h
    exact h
  have hnth_oddQ : ∀ m : ℕ, Nat.nth (fun j => j % 3 ≠ 2) (2 * m + 1) = 3 * m + 1 := by
    intro m
    have h : Nat.nth (fun j => j % 3 ≠ 2) (Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1)) = 3 * m + 1 := Nat.nth_count (hpB m)
    rw [hcount1 m] at h
    exact h
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have hnth : Nat.nth (fun j => ∀ l < j, P15429259963706794659.f1 l < P15429259963706794659.f1 j) (2 * m) = 3 * m := by
      simp only [hP]
      exact hnth_evenQ m
    simp only [P15429259963706794659.a, SequenceMachineLib.memo_apply, A047398, A047398.P3880250006736175098.a, Nat.add_sub_cancel]
    rw [SequenceMachineLib.nth_eq, hnth, hf0 m]
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    rw [hmod]
    push_cast
    ring
  · have hn : n = 2 * m + 1 := hm
    subst hn
    have hnth : Nat.nth (fun j => ∀ l < j, P15429259963706794659.f1 l < P15429259963706794659.f1 j) (2 * m + 1) = 3 * m + 1 := by
      simp only [hP]
      exact hnth_oddQ m
    simp only [P15429259963706794659.a, SequenceMachineLib.memo_apply, A047398, A047398.P3880250006736175098.a, Nat.add_sub_cancel]
    rw [SequenceMachineLib.nth_eq, hnth, hf1 m]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [hmod]
    push_cast
    ring
