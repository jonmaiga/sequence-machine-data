import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(3, n+2)]-(n+5)` -/
theorem A047336.P10968157709495913442.correct : A047336.P10968157709495913442.Spec := by
  have hf1 : ∀ j, P10968157709495913442.f1 j = Nat.lcm 3 (j + 2) := by
    intro j
    simp only [P10968157709495913442.f1, SequenceMachineLib.memo_apply]
  have hm0 : ∀ m, P10968157709495913442.f1 (3 * m) = 9 * m + 6 := by
    intro m
    have hgcd : Nat.gcd 3 (3 * m + 2) = 1 := by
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
    have hgl := Nat.gcd_mul_lcm 3 (3 * m + 2)
    rw [hgcd] at hgl
    have hlcm : Nat.lcm 3 (3 * m + 2) = 3 * (3 * m + 2) := by
      simpa using hgl
    rw [hf1 (3 * m), hlcm]
    ring
  have hm1 : ∀ m, P10968157709495913442.f1 (3 * m + 1) = 3 * m + 3 := by
    intro m
    rw [hf1 (3 * m + 1)]
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact ⟨m + 1, by ring⟩
      · exact ⟨1, by ring⟩
    · exact Nat.dvd_lcm_right 3 (3 * m + 1 + 2)
  have hm2 : ∀ m, P10968157709495913442.f1 (3 * m + 2) = 9 * m + 12 := by
    intro m
    have hgcd : Nat.gcd 3 (3 * m + 2 + 2) = 1 := by
      have h1 : Nat.gcd 3 (3 * m + 2 + 2) ∣ 3 := Nat.gcd_dvd_left 3 (3 * m + 2 + 2)
      have h2 : Nat.gcd 3 (3 * m + 2 + 2) ∣ 3 * m + 2 + 2 := Nat.gcd_dvd_right 3 (3 * m + 2 + 2)
      have hle : Nat.gcd 3 (3 * m + 2 + 2) ≤ 3 := Nat.le_of_dvd (by norm_num) h1
      have hcases : Nat.gcd 3 (3 * m + 2 + 2) = 0 ∨ Nat.gcd 3 (3 * m + 2 + 2) = 1 ∨ Nat.gcd 3 (3 * m + 2 + 2) = 2 ∨ Nat.gcd 3 (3 * m + 2 + 2) = 3 := by omega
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
    have hgl := Nat.gcd_mul_lcm 3 (3 * m + 2 + 2)
    rw [hgcd] at hgl
    have hlcm : Nat.lcm 3 (3 * m + 2 + 2) = 3 * (3 * m + 2 + 2) := by
      simpa using hgl
    rw [hf1 (3 * m + 2), hlcm]
    ring
  have hrep3 : ∀ x : ℕ, ∃ m, x = 3 * m ∨ x = 3 * m + 1 ∨ x = 3 * m + 2 := by
    intro x
    refine ⟨x / 3, ?_⟩
    omega
  have hrep2 : ∀ x : ℕ, ∃ m, x = 2 * m ∨ x = 2 * m + 1 := by
    intro x
    refine ⟨x / 2, ?_⟩
    omega
  have hrec_iff : ∀ j, (∀ l < j, P10968157709495913442.f1 l < P10968157709495913442.f1 j) ↔ j % 3 ≠ 1 := by
    intro j
    obtain ⟨m, hm | hm | hm⟩ := hrep3 j
    · subst hm
      constructor
      · intro _
        omega
      · intro _ l hl
        obtain ⟨k, hk | hk | hk⟩ := hrep3 l
        · subst hk
          rw [hm0 k, hm0 m]
          omega
        · subst hk
          rw [hm1 k, hm0 m]
          omega
        · subst hk
          rw [hm2 k, hm0 m]
          omega
    · subst hm
      constructor
      · intro hrec
        exfalso
        have hlt := hrec (3 * m) (by omega)
        rw [hm0 m, hm1 m] at hlt
        omega
      · intro hbad
        exfalso
        omega
    · subst hm
      constructor
      · intro _
        omega
      · intro _ l hl
        obtain ⟨k, hk | hk | hk⟩ := hrep3 l
        · subst hk
          rw [hm0 k, hm2 m]
          omega
        · subst hk
          rw [hm1 k, hm2 m]
          omega
        · subst hk
          rw [hm2 k, hm2 m]
          omega
  have hcount : ∀ m, Nat.count (fun j => j % 3 ≠ 1) m = m - (m + 1) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hnth_even : ∀ k, Nat.nth (fun j => j % 3 ≠ 1) (2 * k) = 3 * k := by
    intro k
    have hp : (3 * k) % 3 ≠ 1 := by omega
    have hcb : Nat.count (fun j => j % 3 ≠ 1) (3 * k) = 2 * k := by
      rw [hcount]
      omega
    have h1 : Nat.nth (fun j => j % 3 ≠ 1) (Nat.count (fun j => j % 3 ≠ 1) (3 * k)) = 3 * k := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hnth_odd : ∀ k, Nat.nth (fun j => j % 3 ≠ 1) (2 * k + 1) = 3 * k + 2 := by
    intro k
    have hp : (3 * k + 2) % 3 ≠ 1 := by omega
    have hcb : Nat.count (fun j => j % 3 ≠ 1) (3 * k + 2) = 2 * k + 1 := by
      rw [hcount]
      omega
    have h1 : Nat.nth (fun j => j % 3 ≠ 1) (Nat.count (fun j => j % 3 ≠ 1) (3 * k + 2)) = 3 * k + 2 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hb0 : A047336.P15188184093084542706.a 0 = 1 := by
    simp only [A047336.P15188184093084542706.a]
    rw [SequenceMachineLib.rec_of_lt [1, 6] (fun n a => a (n - 2) + 7) (show (0 : ℕ) < [1, 6].length by decide)]
    simp
  have hb1 : A047336.P15188184093084542706.a 1 = 6 := by
    simp only [A047336.P15188184093084542706.a]
    rw [SequenceMachineLib.rec_of_lt [1, 6] (fun n a => a (n - 2) + 7) (show (1 : ℕ) < [1, 6].length by decide)]
    simp
  have hstep : ∀ n, 2 ≤ n → A047336.P15188184093084542706.a n = A047336.P15188184093084542706.a (n - 2) + 7 := by
    intro n hn
    simp only [A047336.P15188184093084542706.a]
    rw [SequenceMachineLib.rec_of_le [1, 6] (fun n a => a (n - 2) + 7) (show [1, 6].length ≤ n by simpa using hn)]
    simp [show n - 2 < n by omega]
  have hpair : ∀ k, A047336.P15188184093084542706.a (2 * k) = 7 * k + 1 ∧ A047336.P15188184093084542706.a (2 * k + 1) = 7 * k + 6 := by
    intro k
    induction k with
    | zero => simp [hb0, hb1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · have h := hstep (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 2 = 2 * k by omega, ih0] at h
        rw [h]
        ring
      · have h := hstep (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, ih1] at h
        rw [h]
        ring
  have hfun : (fun j => ∀ l < j, P10968157709495913442.f1 l < P10968157709495913442.f1 j) = (fun j => j % 3 ≠ 1) := by
    funext j
    exact propext (hrec_iff j)
  intro n
  obtain ⟨k, hk | hk⟩ := hrep2 n
  · subst hk
    simp only [P10968157709495913442.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_even k]
    rw [hm0 k]
    simp only [A047336]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, (hpair k).1]
    push_cast
    ring
  · subst hk
    simp only [P10968157709495913442.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_odd k]
    rw [hm2 k]
    simp only [A047336]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, (hpair k).2]
    push_cast
    ring
