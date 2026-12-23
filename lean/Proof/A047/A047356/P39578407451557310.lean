import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(3, n+1)]-(n+2)` -/
theorem A047356.P39578407451557310.correct : A047356.P39578407451557310.Spec := by
  have hf1 : ∀ j, P39578407451557310.f1 j = Nat.lcm 3 (j + 1) := by
    intro j
    simp only [P39578407451557310.f1, SequenceMachineLib.memo_apply]
  have hdiv : ∀ j, 3 ∣ j + 1 → P39578407451557310.f1 j = j + 1 := by
    intro j hj
    rw [hf1 j]
    exact Nat.dvd_antisymm (Nat.lcm_dvd hj (dvd_refl (j + 1))) (Nat.dvd_lcm_right 3 (j + 1))
  have hndvd : ∀ j, ¬ 3 ∣ j + 1 → P39578407451557310.f1 j = 3 * (j + 1) := by
    intro j hj
    have hgcd : Nat.gcd 3 (j + 1) = 1 := by
      have h1 : Nat.gcd 3 (j + 1) ∣ 3 := Nat.gcd_dvd_left 3 (j + 1)
      have h2 : Nat.gcd 3 (j + 1) ∣ j + 1 := Nat.gcd_dvd_right 3 (j + 1)
      have hle : Nat.gcd 3 (j + 1) ≤ 3 := Nat.le_of_dvd (by norm_num) h1
      have hcases : Nat.gcd 3 (j + 1) = 0 ∨ Nat.gcd 3 (j + 1) = 1 ∨ Nat.gcd 3 (j + 1) = 2 ∨ Nat.gcd 3 (j + 1) = 3 := by omega
      rcases hcases with h | h | h | h
      · exfalso
        rw [h] at h2
        omega
      · exact h
      · exfalso
        rw [h] at h1
        omega
      · exfalso
        rw [h] at h2
        exact hj h2
    have hgl := Nat.gcd_mul_lcm 3 (j + 1)
    rw [hgcd] at hgl
    rw [hf1 j]
    simpa using hgl
  have hbnd : ∀ l, P39578407451557310.f1 l ≤ 3 * (l + 1) := by
    intro l
    by_cases hl : 3 ∣ l + 1
    · rw [hdiv l hl]
      omega
    · rw [hndvd l hl]
  have hrec_iff : ∀ j, (∀ l < j, P39578407451557310.f1 l < P39578407451557310.f1 j) ↔ j % 3 ≠ 2 := by
    intro j
    constructor
    · intro hrec hbad
      have hlt := hrec (j - 1) (by omega)
      rw [hndvd (j - 1) (by omega), hdiv j (by omega)] at hlt
      have hj : (j - 1) + 1 = j := by omega
      rw [hj] at hlt
      omega
    · intro hj l hl
      rw [hndvd j (by omega)]
      have hb := hbnd l
      omega
  have hfun : (fun j => ∀ l < j, P39578407451557310.f1 l < P39578407451557310.f1 j) = (fun j => j % 3 ≠ 2) := by
    funext j
    exact propext (hrec_iff j)
  have hf_even : ∀ m, P39578407451557310.f1 (3 * m) = 9 * m + 3 := by
    intro m
    rw [hndvd (3 * m) (by omega)]
    ring
  have hf_odd : ∀ m, P39578407451557310.f1 (3 * m + 1) = 9 * m + 6 := by
    intro m
    rw [hndvd (3 * m + 1) (by omega)]
    ring
  have hcount3 : ∀ m, Nat.count (fun j => j % 3 ≠ 2) (3 * m) = 2 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hc1 : Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) = Nat.count (fun j => j % 3 ≠ 2) (3 * m) + 1 := by
        have hp0 : (3 * m) % 3 ≠ 2 := by omega
        simp [Nat.count_succ, hp0]
      have hc2 : Nat.count (fun j => j % 3 ≠ 2) (3 * m + 2) = Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) + 1 := by
        have heq : 3 * m + 2 = (3 * m + 1) + 1 := by ring
        rw [heq]
        have hp1 : (3 * m + 1) % 3 ≠ 2 := by omega
        simp [Nat.count_succ, hp1]
      have hc3 : Nat.count (fun j => j % 3 ≠ 2) (3 * m + 3) = Nat.count (fun j => j % 3 ≠ 2) (3 * m + 2) := by
        have heq : 3 * m + 3 = (3 * m + 2) + 1 := by ring
        rw [heq]
        have hp2 : ¬ ((3 * m + 2) % 3 ≠ 2) := by omega
        simp [Nat.count_succ, hp2]
      have heq : 3 * (m + 1) = 3 * m + 3 := by ring
      rw [heq, hc3, hc2, hc1, ih]
      omega
  have hcount1 : ∀ m, Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) = 2 * m + 1 := by
    intro m
    have hp0 : (3 * m) % 3 ≠ 2 := by omega
    simp [Nat.count_succ, hp0, hcount3 m]
  have hnth_even : ∀ m, Nat.nth (fun j => j % 3 ≠ 2) (2 * m) = 3 * m := by
    intro m
    have hp : (3 * m) % 3 ≠ 2 := by omega
    have h1 : Nat.nth (fun j => j % 3 ≠ 2) (Nat.count (fun j => j % 3 ≠ 2) (3 * m)) = 3 * m := Nat.nth_count hp
    rw [hcount3 m] at h1
    exact h1
  have hnth_odd : ∀ m, Nat.nth (fun j => j % 3 ≠ 2) (2 * m + 1) = 3 * m + 1 := by
    intro m
    have hp : (3 * m + 1) % 3 ≠ 2 := by omega
    have h1 : Nat.nth (fun j => j % 3 ≠ 2) (Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1)) = 3 * m + 1 := Nat.nth_count hp
    rw [hcount1 m] at h1
    exact h1
  have hb0 : A047356.P11937709800670156664.a 0 = 1 := by
    have hlt : (0 : ℕ) < ([1] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([1] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) hlt
    simp only [A047356.P11937709800670156664.a]
    simpa using h
  have hb_succ : ∀ n, A047356.P11937709800670156664.a (n + 1) = 7 * ((n : ℤ) + 2) - A047356.P11937709800670156664.a n - 10 := by
    intro n
    have hle : ([1] : List ℤ).length ≤ n + 1 := by simp
    have h := SequenceMachineLib.rec_of_le ([1] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) hle
    simp only [A047356.P11937709800670156664.a] at h ⊢
    rw [h]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hb_pair : ∀ m, A047356.P11937709800670156664.a (2 * m) = 7 * (m : ℤ) + 1 ∧ A047356.P11937709800670156664.a (2 * m + 1) = 7 * (m : ℤ) + 3 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hb0
      · have h := hb_succ 0
        rw [hb0] at h
        simpa using h
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047356.P11937709800670156664.a (2 * (m + 1)) = 7 * ((m + 1 : ℕ) : ℤ) + 1 := by
        have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [heq, hb_succ (2 * m + 1), ih1]
        push_cast
        ring
      have hodd : A047356.P11937709800670156664.a (2 * (m + 1) + 1) = 7 * ((m + 1 : ℕ) : ℤ) + 3 := by
        have heq : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by ring
        rw [heq, hb_succ (2 * (m + 1)), heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hA : ∀ k, A047356 (k + 1) = A047356.P11937709800670156664.a k := by
    intro k
    simp only [A047356, Nat.add_sub_cancel]
  have hrep : ∀ x : ℕ, ∃ m, x = 2 * m ∨ x = 2 * m + 1 := by
    intro x
    refine ⟨x / 2, ?_⟩
    omega
  intro n
  obtain ⟨m, hm | hm⟩ := hrep n
  · subst hm
    simp only [P39578407451557310.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    rw [hnth_even m, hf_even m, hA (2 * m), (hb_pair m).1]
    push_cast
    ring
  · subst hm
    simp only [P39578407451557310.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    rw [hnth_odd m, hf_odd m, hA (2 * m + 1), (hb_pair m).2]
    push_cast
    ring
