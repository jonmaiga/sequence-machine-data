import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `filter[2*n, gcd(3, #)]+1` -/
theorem A047270.P3802587957445880915.correct : A047270.P3802587957445880915.Spec := by
  unfold A047270.P3802587957445880915.Spec
  intro n
  have hf1 : ∀ j : ℕ, P3802587957445880915.f1 j = 2 * j := by
    intro j
    simp only [P3802587957445880915.f1, SequenceMachineLib.memo_apply]
  have hiff : ∀ j : ℕ, Nat.gcd 3 (P3802587957445880915.f1 j) = 1 ↔ j % 3 ≠ 0 := by
    intro j
    rw [hf1 j]
    constructor
    · intro hg hmod
      have h3dvdj : 3 ∣ j := ⟨j / 3, by omega⟩
      have h3dvd2j : 3 ∣ 2 * j := by
        obtain ⟨k, hk⟩ := h3dvdj
        exact ⟨2 * k, by omega⟩
      have h3gcd : 3 ∣ Nat.gcd 3 (2 * j) := Nat.dvd_gcd dvd_rfl h3dvd2j
      rw [hg] at h3gcd
      norm_num at h3gcd
    · intro hmod
      have hndvd : ¬ 3 ∣ j := by
        intro hd
        apply hmod
        obtain ⟨k, hk⟩ := hd
        omega
      have hdvd3 : Nat.gcd 3 (2 * j) ∣ 3 := Nat.gcd_dvd_left 3 (2 * j)
      have hle : Nat.gcd 3 (2 * j) ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
      have hne0 : Nat.gcd 3 (2 * j) ≠ 0 := by
        intro hg0
        rw [hg0] at hdvd3
        obtain ⟨c, hc⟩ := hdvd3
        simp at hc
      have hne2 : Nat.gcd 3 (2 * j) ≠ 2 := by
        intro hg2
        rw [hg2] at hdvd3
        norm_num at hdvd3
      have hne3 : Nat.gcd 3 (2 * j) ≠ 3 := by
        intro hg3
        have hd : 3 ∣ 2 * j := by
          have hdvd := Nat.gcd_dvd_right 3 (2 * j)
          rwa [hg3] at hdvd
        apply hndvd
        obtain ⟨k, hk⟩ := hd
        rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t, by omega⟩
        · exfalso
          omega
      omega
  have hb0 : A047270.P15727693448876190263.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [3, 5] (fun n a => a (n - 2) + 6) (show (0 : ℕ) < [3, 5].length by norm_num)
    simpa [A047270.P15727693448876190263.a] using h
  have hb1 : A047270.P15727693448876190263.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [3, 5] (fun n a => a (n - 2) + 6) (show (1 : ℕ) < [3, 5].length by norm_num)
    simpa [A047270.P15727693448876190263.a] using h
  have hb_step : ∀ m : ℕ, 2 ≤ m → A047270.P15727693448876190263.a m = A047270.P15727693448876190263.a (m - 2) + 6 := by
    intro m hm
    have hlen : ([3, 5] : List ℕ).length ≤ m := by exact hm
    have h := SequenceMachineLib.rec_of_le [3, 5] (fun n a => a (n - 2) + 6) hlen
    have hlt : m - 2 < m := by omega
    simpa [A047270.P15727693448876190263.a, hlt] using h
  have hb_pair : ∀ k : ℕ, A047270.P15727693448876190263.a (2 * k) = 3 + 6 * k ∧ A047270.P15727693448876190263.a (2 * k + 1) = 5 + 6 * k := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hb0, by simpa using hb1⟩
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · have hstep := hb_step (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 2 = 2 * k by omega, ih0] at hstep
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, hstep]
        ring
      · have hstep := hb_step (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 2 = 2 * k + 1 by omega, ih1] at hstep
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, hstep]
        ring
  have hcount_pair : ∀ k : ℕ, Nat.count (fun j => j % 3 ≠ 0) (3 * k + 1) = 2 * k ∧ Nat.count (fun j => j % 3 ≠ 0) (3 * k + 2) = 2 * k + 1 := by
    intro k
    induction k with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have cs1 : Nat.count (fun j => j % 3 ≠ 0) (3 * k + 2) = Nat.count (fun j => j % 3 ≠ 0) (3 * k + 1) + 1 := by
        rw [show 3 * k + 2 = (3 * k + 1) + 1 by ring, Nat.count_succ]
        simp [show (3 * k + 1) % 3 ≠ 0 by omega]
      have cs2 : Nat.count (fun j => j % 3 ≠ 0) (3 * k + 3) = Nat.count (fun j => j % 3 ≠ 0) (3 * k + 2) + 1 := by
        rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, Nat.count_succ]
        simp [show (3 * k + 2) % 3 ≠ 0 by omega]
      have cs3 : Nat.count (fun j => j % 3 ≠ 0) (3 * k + 4) = Nat.count (fun j => j % 3 ≠ 0) (3 * k + 3) := by
        rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, Nat.count_succ]
        simp [show (3 * k + 3) % 3 = 0 by omega]
      have cs4 : Nat.count (fun j => j % 3 ≠ 0) (3 * k + 5) = Nat.count (fun j => j % 3 ≠ 0) (3 * k + 4) + 1 := by
        rw [show 3 * k + 5 = (3 * k + 4) + 1 by ring, Nat.count_succ]
        simp [show (3 * k + 4) % 3 ≠ 0 by omega]
      constructor
      · rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring, cs3, cs2, cs1, ih1]
        ring
      · rw [show 3 * (k + 1) + 2 = 3 * k + 5 by ring, cs4, cs3, cs2, cs1, ih1]
        ring
  have hnth_congr : Nat.nth (fun j => Nat.gcd 3 (P3802587957445880915.f1 j) = 1) n = Nat.nth (fun j => j % 3 ≠ 0) n := by
    first
      | exact congrFun (Nat.nth_congr hiff) n
      | (apply Nat.nth_congr; intro j; exact hiff j)
      | simp only [hiff]
  have hnth_val : Nat.nth (fun j => j % 3 ≠ 0) n = n + 1 + n / 2 := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hp : (fun j => j % 3 ≠ 0) (3 * k + 1) := by
        show (3 * k + 1) % 3 ≠ 0
        omega
      have hcnt : Nat.nth (fun j => j % 3 ≠ 0) (Nat.count (fun j => j % 3 ≠ 0) (3 * k + 1)) = 3 * k + 1 := @Nat.nth_count (fun j => j % 3 ≠ 0) _ (3 * k + 1) hp
      rw [(hcount_pair k).1] at hcnt
      rw [hk, show (k + k) / 2 = k by omega, show k + k = 2 * k by ring, hcnt]
      ring
    · have hp : (fun j => j % 3 ≠ 0) (3 * k + 2) := by
        show (3 * k + 2) % 3 ≠ 0
        omega
      have hcnt : Nat.nth (fun j => j % 3 ≠ 0) (Nat.count (fun j => j % 3 ≠ 0) (3 * k + 2)) = 3 * k + 2 := @Nat.nth_count (fun j => j % 3 ≠ 0) _ (3 * k + 2) hp
      rw [(hcount_pair k).2] at hcnt
      rw [hk, show (2 * k + 1) / 2 = k by omega, hcnt]
      ring
  have ha : P3802587957445880915.a n = 2 * (n + 1 + n / 2) + 1 := by
    simp only [P3802587957445880915.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth_congr, hnth_val, hf1 (n + 1 + n / 2)]
  have h_eq : P3802587957445880915.a n = A047270.P15727693448876190263.a n := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      rw [ha, show (k + k) / 2 = k by omega, show k + k = 2 * k by ring, (hb_pair k).1]
      ring
    · subst hk
      rw [ha, show (2 * k + 1) / 2 = k by omega, (hb_pair k).2]
      ring
  have hR : A047270 (n + 1) = (A047270.P15727693448876190263.a n : ℤ) := by
    simp [A047270]
  rw [hR, h_eq]
