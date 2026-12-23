import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(3, n+1)]-(n+1)` -/
theorem A047348.P8991218788912773993.correct : A047348.P8991218788912773993.Spec := by
  intro n
  have hLcmNot : ∀ m : ℕ, ¬ 3 ∣ m → Nat.lcm 3 m = 3 * m := by
    intro m hm
    have hgcd : Nat.gcd 3 m = 1 := by
      rcases (Nat.dvd_prime (show Nat.Prime 3 by norm_num)).mp (Nat.gcd_dvd_left 3 m) with h | h
      · exact h
      · exfalso
        have hdvd := Nat.gcd_dvd_right 3 m
        rw [h] at hdvd
        exact hm hdvd
    have h := Nat.gcd_mul_lcm 3 m
    rw [hgcd] at h
    simp only [Nat.one_mul] at h
    exact h
  have hLcmDvd : ∀ m : ℕ, 3 ∣ m → Nat.lcm 3 m = m := by
    intro m hm
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd hm dvd_rfl
    · exact Nat.dvd_lcm_right 3 m
  have hf_not : ∀ j : ℕ, ¬ 3 ∣ (j + 1) → P8991218788912773993.f1 j = 3 * (j + 1) := by
    intro j hj
    simp only [P8991218788912773993.f1, SequenceMachineLib.memo_apply]
    exact hLcmNot (j + 1) hj
  have hf_dvd : ∀ j : ℕ, 3 ∣ (j + 1) → P8991218788912773993.f1 j = j + 1 := by
    intro j hj
    simp only [P8991218788912773993.f1, SequenceMachineLib.memo_apply]
    exact hLcmDvd (j + 1) hj
  have hP : ∀ j : ℕ, (∀ l < j, P8991218788912773993.f1 l < P8991218788912773993.f1 j) ↔ ¬ 3 ∣ (j + 1) := by
    intro j
    by_cases hdvd : 3 ∣ (j + 1)
    · constructor
      · intro hj
        exfalso
        have hdvd' := hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hj2 : 2 ≤ j := by omega
        have hlt := hj (j - 1) (by omega)
        have hnot : ¬ 3 ∣ ((j - 1) + 1) := by
          intro hd2
          obtain ⟨a, ha⟩ := hd2
          omega
        rw [hf_not (j - 1) hnot, hf_dvd j hdvd'] at hlt
        have heq : (j - 1) + 1 = j := by omega
        rw [heq] at hlt
        omega
      · intro hnot
        exact absurd hdvd hnot
    · constructor
      · intro _
        exact hdvd
      · intro _ l hl
        rw [hf_not j hdvd]
        by_cases hdl : 3 ∣ (l + 1)
        · rw [hf_dvd l hdl]
          omega
        · rw [hf_not l hdl]
          omega
  have hcount0 : ∀ q : ℕ, Nat.count (fun j : ℕ => ¬ 3 ∣ (j + 1)) (3 * q) = 2 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : ¬ 3 ∣ (3 * q + 1) := by
        rintro ⟨a, ha⟩
        omega
      have h2 : ¬ 3 ∣ ((3 * q + 1) + 1) := by
        rintro ⟨a, ha⟩
        omega
      have h3 : 3 ∣ (((3 * q + 1) + 1) + 1) := by
        refine ⟨q + 1, by ring⟩
      have ht : 3 * (q + 1) = ((3 * q + 1) + 1) + 1 := by ring
      rw [ht, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      simp [h1, h2, h3] <;> omega
  have hcount1 : ∀ q : ℕ, Nat.count (fun j : ℕ => ¬ 3 ∣ (j + 1)) (3 * q + 1) = 2 * q + 1 := by
    intro q
    have h1 : ¬ 3 ∣ (3 * q + 1) := by
      rintro ⟨a, ha⟩
      omega
    rw [Nat.count_succ, hcount0 q]
    simp [h1]
  have hnth0 : ∀ q : ℕ, Nat.nth (fun j : ℕ => ¬ 3 ∣ (j + 1)) (2 * q) = 3 * q := by
    intro q
    have hQ0 : ¬ 3 ∣ (3 * q + 1) := by
      rintro ⟨a, ha⟩
      omega
    have h : Nat.nth (fun j : ℕ => ¬ 3 ∣ (j + 1)) (Nat.count (fun j : ℕ => ¬ 3 ∣ (j + 1)) (3 * q)) = 3 * q := Nat.nth_count hQ0
    rw [hcount0 q] at h
    exact h
  have hnth1 : ∀ q : ℕ, Nat.nth (fun j : ℕ => ¬ 3 ∣ (j + 1)) (2 * q + 1) = 3 * q + 1 := by
    intro q
    have hQ1 : ¬ 3 ∣ ((3 * q + 1) + 1) := by
      rintro ⟨a, ha⟩
      omega
    have h : Nat.nth (fun j : ℕ => ¬ 3 ∣ (j + 1)) (Nat.count (fun j : ℕ => ¬ 3 ∣ (j + 1)) (3 * q + 1)) = 3 * q + 1 := Nat.nth_count hQ1
    rw [hcount1 q] at h
    exact h
  have hnth_rec0 : ∀ q : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P8991218788912773993.f1 l < P8991218788912773993.f1 j) (2 * q) = 3 * q := by
    intro q
    simp only [hP]
    exact hnth0 q
  have hnth_rec1 : ∀ q : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P8991218788912773993.f1 l < P8991218788912773993.f1 j) (2 * q + 1) = 3 * q + 1 := by
    intro q
    simp only [hP]
    exact hnth1 q
  have ha_even : ∀ q : ℕ, P8991218788912773993.a (2 * q) = 7 * (q : ℤ) + 2 := by
    intro q
    have hnot : ¬ 3 ∣ (3 * q + 1) := by
      rintro ⟨a, ha⟩
      omega
    have hf : P8991218788912773993.f1 (3 * q) = 3 * (3 * q + 1) := hf_not (3 * q) hnot
    simp only [P8991218788912773993.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth_rec0 q, hf]
    push_cast
    ring
  have ha_odd : ∀ q : ℕ, P8991218788912773993.a (2 * q + 1) = 7 * (q : ℤ) + 4 := by
    intro q
    have hnot : ¬ 3 ∣ ((3 * q + 1) + 1) := by
      rintro ⟨a, ha⟩
      omega
    have hf : P8991218788912773993.f1 (3 * q + 1) = 3 * ((3 * q + 1) + 1) := hf_not (3 * q + 1) hnot
    simp only [P8991218788912773993.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth_rec1 q, hf]
    push_cast
    ring
  have hb0 : A047348.P8293776699486499960.a 0 = 2 := by
    have hrec := SequenceMachineLib.rec_of_lt [(2 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) (show (0 : ℕ) < [(2 : ℤ)].length by simp)
    simpa [A047348.P8293776699486499960.a] using hrec
  have hb_succ : ∀ n : ℕ, A047348.P8293776699486499960.a (n + 1) = 7 * ((n : ℤ) + 2) - A047348.P8293776699486499960.a n - 8 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le [(2 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) (show [(2 : ℤ)].length ≤ n + 1 by simp)
    simp only [A047348.P8293776699486499960.a]
    rw [hrec]
    dsimp only
    simp only [Nat.add_sub_cancel, (show n < n + 1 by omega), if_true]
    push_cast
    ring
  have hb_pair : ∀ q : ℕ, A047348.P8293776699486499960.a (2 * q) = 7 * (q : ℤ) + 2 ∧ A047348.P8293776699486499960.a (2 * q + 1) = 7 * (q : ℤ) + 4 := by
    intro q
    induction q with
    | zero =>
      constructor
      · simp [hb0]
      · have h := hb_succ 0
        rw [hb0] at h
        norm_num at h
        norm_num
        exact h
    | succ q ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047348.P8293776699486499960.a (2 * (q + 1)) = 7 * ((q + 1 : ℕ) : ℤ) + 2 := by
        rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, hb_succ (2 * q + 1), ih1]
        push_cast
        ring
      have hodd : A047348.P8293776699486499960.a (2 * (q + 1) + 1) = 7 * ((q + 1 : ℕ) : ℤ) + 4 := by
        rw [show 2 * (q + 1) + 1 = (2 * (q + 1)) + 1 by ring, hb_succ (2 * (q + 1)), heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hn : n = 2 * q := by omega
    subst hn
    have hR : A047348 (2 * q + 1) = A047348.P8293776699486499960.a (2 * q) := by
      simp only [A047348, Nat.add_sub_cancel]
    rw [ha_even q, hR, (hb_pair q).1]
  · subst hq
    have hR : A047348 (2 * q + 1 + 1) = A047348.P8293776699486499960.a (2 * q + 1) := by
      simp only [A047348, Nat.add_sub_cancel]
    rw [ha_odd q, hR, (hb_pair q).2]
