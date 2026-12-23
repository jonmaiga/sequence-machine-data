import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(3, n+1)+1]-n` -/
theorem A047288.P16189543007811585024.correct : A047288.P16189543007811585024.Spec := by
  have hf1eq : ∀ j, P16189543007811585024.f1 j = Nat.lcm 3 (j + 1) + 1 := by
    intro j
    simp only [P16189543007811585024.f1, SequenceMachineLib.memo_apply]
  have hrep3 : ∀ x : ℕ, ∃ m, x = 3 * m ∨ x = 3 * m + 1 ∨ x = 3 * m + 2 := by
    intro x
    refine ⟨x / 3, ?_⟩
    have h := Nat.div_add_mod x 3
    have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> omega
  have hrep2 : ∀ x : ℕ, ∃ m, x = 2 * m ∨ x = 2 * m + 1 := by
    intro x
    refine ⟨x / 2, ?_⟩
    have h := Nat.div_add_mod x 2
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod with hm | hm <;> omega
  have hgcd_one1 : ∀ m, Nat.gcd 3 (3 * m + 1) = 1 := by
    intro m
    have h1 : Nat.gcd 3 (3 * m + 1) ∣ 3 := Nat.gcd_dvd_left 3 (3 * m + 1)
    have h2 : Nat.gcd 3 (3 * m + 1) ∣ 3 * m + 1 := Nat.gcd_dvd_right 3 (3 * m + 1)
    have hle : Nat.gcd 3 (3 * m + 1) ≤ 3 := Nat.le_of_dvd (by norm_num) h1
    have hcases : Nat.gcd 3 (3 * m + 1) = 0 ∨ Nat.gcd 3 (3 * m + 1) = 1 ∨ Nat.gcd 3 (3 * m + 1) = 2 ∨ Nat.gcd 3 (3 * m + 1) = 3 := by omega
    rcases hcases with h | h | h | h
    · exfalso
      rw [h] at h1
      omega
    · exact h
    · exfalso
      rw [h] at h1
      omega
    · exfalso
      rw [h] at h2
      omega
  have hgcd_one2 : ∀ m, Nat.gcd 3 (3 * m + 2) = 1 := by
    intro m
    have h1 : Nat.gcd 3 (3 * m + 2) ∣ 3 := Nat.gcd_dvd_left 3 (3 * m + 2)
    have h2 : Nat.gcd 3 (3 * m + 2) ∣ 3 * m + 2 := Nat.gcd_dvd_right 3 (3 * m + 2)
    have hle : Nat.gcd 3 (3 * m + 2) ≤ 3 := Nat.le_of_dvd (by norm_num) h1
    have hcases : Nat.gcd 3 (3 * m + 2) = 0 ∨ Nat.gcd 3 (3 * m + 2) = 1 ∨ Nat.gcd 3 (3 * m + 2) = 2 ∨ Nat.gcd 3 (3 * m + 2) = 3 := by omega
    rcases hcases with h | h | h | h
    · exfalso
      rw [h] at h1
      omega
    · exact h
    · exfalso
      rw [h] at h1
      omega
    · exfalso
      rw [h] at h2
      omega
  have hf_mod0 : ∀ m, P16189543007811585024.f1 (3 * m) = 9 * m + 4 := by
    intro m
    have hgl := Nat.gcd_mul_lcm 3 (3 * m + 1)
    rw [hgcd_one1 m] at hgl
    rw [hf1eq (3 * m)]
    omega
  have hf_mod1 : ∀ m, P16189543007811585024.f1 (3 * m + 1) = 9 * m + 7 := by
    intro m
    have hgl := Nat.gcd_mul_lcm 3 (3 * m + 2)
    rw [hgcd_one2 m] at hgl
    rw [hf1eq (3 * m + 1)]
    have e : 3 * m + 1 + 1 = 3 * m + 2 := by ring
    rw [e]
    omega
  have hf_mod2_le : ∀ m, P16189543007811585024.f1 (3 * m + 2) ≤ 3 * m + 4 := by
    intro m
    rw [hf1eq (3 * m + 2)]
    have hdvd : Nat.lcm 3 (3 * m + 2 + 1) ∣ 3 * m + 3 := by
      apply Nat.lcm_dvd
      · exact ⟨m + 1, by ring⟩
      · exact ⟨1, by ring⟩
    have hle : Nat.lcm 3 (3 * m + 2 + 1) ≤ 3 * m + 3 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hrec_iff : ∀ j, (∀ l < j, P16189543007811585024.f1 l < P16189543007811585024.f1 j) ↔ j % 3 ≠ 2 := by
    intro j
    obtain ⟨m, hm | hm | hm⟩ := hrep3 j
    · subst hm
      constructor
      · intro _
        omega
      · intro _ l hl
        obtain ⟨k, hk | hk | hk⟩ := hrep3 l
        · subst hk
          rw [hf_mod0 k, hf_mod0 m]
          omega
        · subst hk
          rw [hf_mod1 k, hf_mod0 m]
          omega
        · subst hk
          have hle := hf_mod2_le k
          rw [hf_mod0 m]
          omega
    · subst hm
      constructor
      · intro _
        omega
      · intro _ l hl
        obtain ⟨k, hk | hk | hk⟩ := hrep3 l
        · subst hk
          rw [hf_mod0 k, hf_mod1 m]
          omega
        · subst hk
          rw [hf_mod1 k, hf_mod1 m]
          omega
        · subst hk
          have hle := hf_mod2_le k
          rw [hf_mod1 m]
          omega
    · subst hm
      constructor
      · intro hrec
        exfalso
        have hlt := hrec (3 * m + 1) (by omega)
        rw [hf_mod1 m] at hlt
        have hle := hf_mod2_le m
        omega
      · intro hbad
        exfalso
        omega
  have hfun : (fun j => ∀ l < j, P16189543007811585024.f1 l < P16189543007811585024.f1 j) = (fun j => j % 3 ≠ 2) := by
    funext j
    exact propext (hrec_iff j)
  have hcount3 : ∀ m, Nat.count (fun j => j % 3 ≠ 2) (3 * m) = 2 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have harg : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
      rw [harg, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      split_ifs <;> omega
  have hcount31 : ∀ m, Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) = 2 * m + 1 := by
    intro m
    rw [Nat.count_succ, hcount3 m]
    split_ifs <;> omega
  have hnth_even : ∀ m, Nat.nth (fun j => j % 3 ≠ 2) (2 * m) = 3 * m := by
    intro m
    have hp : (fun j => j % 3 ≠ 2) (3 * m) := by
      show (3 * m) % 3 ≠ 2
      omega
    have hc : Nat.count (fun j => j % 3 ≠ 2) (3 * m) = 2 * m := hcount3 m
    have h1 : Nat.nth (fun j => j % 3 ≠ 2) (Nat.count (fun j => j % 3 ≠ 2) (3 * m)) = 3 * m := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hnth_odd : ∀ m, Nat.nth (fun j => j % 3 ≠ 2) (2 * m + 1) = 3 * m + 1 := by
    intro m
    have hp : (fun j => j % 3 ≠ 2) (3 * m + 1) := by
      show (3 * m + 1) % 3 ≠ 2
      omega
    have hc : Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1) = 2 * m + 1 := hcount31 m
    have h1 : Nat.nth (fun j => j % 3 ≠ 2) (Nat.count (fun j => j % 3 ≠ 2) (3 * m + 1)) = 3 * m + 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hB0 : A047288.P5430313875407042524.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := 0) (by simp)
    exact h
  have hBstep : ∀ n, 1 ≤ n → A047288.P5430313875407042524.a n = (7 * (n + 1) : ℤ) - A047288.P5430313875407042524.a (n - 1) - 4 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([4] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := n) (by simpa using hn)
    dsimp only at h
    rw [if_pos hlt] at h
    exact h
  have hB1 : A047288.P5430313875407042524.a 1 = 6 := by
    have h := hBstep 1 (by norm_num)
    rw [show (1 : ℕ) - 1 = 0 from rfl, hB0] at h
    norm_num at h
    linarith
  have hBpair : ∀ m, A047288.P5430313875407042524.a (2 * m) = 7 * (m : ℤ) + 4 ∧ A047288.P5430313875407042524.a (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using hB0
      · simpa using hB1
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047288.P5430313875407042524.a (2 * (m + 1)) = 7 * (m : ℤ) + 11 := by
        have hstep := hBstep (2 * (m + 1)) (by omega)
        have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [e, ih1] at hstep
        rw [hstep]
        push_cast
        ring
      have hodd : A047288.P5430313875407042524.a (2 * (m + 1) + 1) = 7 * (m : ℤ) + 13 := by
        have hstep := hBstep (2 * (m + 1) + 1) (by omega)
        have e : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
        rw [e, heven] at hstep
        rw [hstep]
        push_cast
        ring
      constructor
      · rw [heven]
        push_cast
        ring
      · rw [hodd]
        push_cast
        ring
  intro n
  obtain ⟨m, hm | hm⟩ := hrep2 n
  · subst hm
    have ha : P16189543007811585024.a (2 * m) = 7 * (m : ℤ) + 4 := by
      simp only [P16189543007811585024.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_even, hf_mod0]
      push_cast
      ring
    have hb := (hBpair m).1
    rw [ha]
    simp only [A047288]
    show 7 * (m : ℤ) + 4 = A047288.P5430313875407042524.a (2 * m)
    exact hb.symm
  · subst hm
    have ha : P16189543007811585024.a (2 * m + 1) = 7 * (m : ℤ) + 6 := by
      simp only [P16189543007811585024.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_odd, hf_mod1]
      push_cast
      ring
    have hb := (hBpair m).2
    rw [ha]
    simp only [A047288]
    show 7 * (m : ℤ) + 6 = A047288.P5430313875407042524.a (2 * m + 1)
    exact hb.symm
