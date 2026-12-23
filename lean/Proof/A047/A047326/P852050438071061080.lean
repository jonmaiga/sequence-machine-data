import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n-2, (n-3)*(n-3)%7]` -/
theorem A047326.P852050438071061080.correct : A047326.P852050438071061080.Spec := by
  intro n
  have hp_iff : ∀ j : ℕ, (A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) ↔ ¬ (j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    simp only [A047326.P852050438071061080.f1, A047326.P852050438071061080.f2, SequenceMachineLib.memo_apply]
    by_cases hj : j < 3
    · interval_cases j <;> decide
    · have ht : Int.tmod ((j : ℤ) - 3) 7 = (((j - 3) % 7 : ℕ) : ℤ) := by
        have hcast : ((j : ℤ) - 3) = (((j - 3) : ℕ) : ℤ) := by omega
        rw [hcast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
        omega
      rw [ht]
      have hcase : (j - 3) % 7 = 0 ∨ (j - 3) % 7 = 1 ∨ (j - 3) % 7 = 2 ∨ (j - 3) % 7 = 3 ∨ (j - 3) % 7 = 4 ∨ (j - 3) % 7 = 5 ∨ (j - 3) % 7 = 6 := by
        have hlt := Nat.mod_lt (j - 3) (show 0 < 7 by norm_num)
        omega
      rcases hcase with h | h | h | h | h | h | h <;> rw [h] <;> omega
  have hpF : ∀ m : ℕ, A047326.P852050438071061080.f1 (m + 2 * ((m + 2) / 5)) < A047326.P852050438071061080.f2 (m + 2 * ((m + 2) / 5)) := by
    intro m
    rw [hp_iff]
    omega
  have hFsurj : ∀ j : ℕ, A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j → ∃ m : ℕ, m + 2 * ((m + 2) / 5) = j := by
    intro j hj
    have hjmod := (hp_iff j).mp hj
    refine ⟨j - 2 * ((j + 4) / 7), ?_⟩
    omega
  have hFstrict : StrictMono (fun m : ℕ => m + 2 * ((m + 2) / 5)) := by
    intro a b hab
    dsimp only
    omega
  have hinf : Set.Infinite {j : ℕ | A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j} := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    exact ⟨(a + 1) + 2 * (((a + 1) + 2) / 5), hpF (a + 1), by omega⟩
  have hcountF : ∀ n : ℕ, Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (n + 2 * ((n + 2) / 5)) = n := by
    intro n
    have hset : (Finset.range (n + 2 * ((n + 2) / 5))).filter (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) = (Finset.range n).image (fun m : ℕ => m + 2 * ((m + 2) / 5)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hjlt, hjp⟩
        obtain ⟨m, hm⟩ := hFsurj j hjp
        exact ⟨m, by omega, hm⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨by omega, hpF m⟩
    rw [Nat.count_eq_card_filter_range, hset, Finset.card_image_of_injective _ hFstrict.injective, Finset.card_range]
  have hcount_mono : ∀ {a b : ℕ}, a ≤ b → Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) a ≤ Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) b := by
    intro a b hab
    simp only [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hnthF : ∀ n : ℕ, Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n = n + 2 * ((n + 2) / 5) := by
    intro n
    have hmem : A047326.P852050438071061080.f1 (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n) < A047326.P852050438071061080.f2 (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n) := Nat.nth_mem_of_infinite hinf n
    have hcount_nth : Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n) = n := Nat.count_nth_of_infinite hinf n
    have hcount_F : Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (n + 2 * ((n + 2) / 5)) = n := hcountF n
    rcases lt_trichotomy (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n) (n + 2 * ((n + 2) / 5)) with h | h | h
    · have hle : Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n + 1) ≤ Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (n + 2 * ((n + 2) / 5)) := hcount_mono (by omega)
      have hsucc : Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n + 1) = Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n) + 1 := by
        rw [Nat.count_succ]
        simp [hmem]
      omega
    · exact h
    · have hle : Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) ((n + 2 * ((n + 2) / 5)) + 1) ≤ Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (Nat.nth (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) n) := hcount_mono (by omega)
      have hsucc : Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) ((n + 2 * ((n + 2) / 5)) + 1) = Nat.count (fun j : ℕ => A047326.P852050438071061080.f1 j < A047326.P852050438071061080.f2 j) (n + 2 * ((n + 2) / 5)) + 1 := by
        rw [Nat.count_succ]
        simp [hpF n]
      omega
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hb : ∀ n : ℕ, SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = (((n + 2 * ((n + 2) / 5)) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 6
    · interval_cases n <;> simp only [hb0, hb1, hb2, hb3, hb4, hb5] <;> norm_num
    · have hrec : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
        have hlen1 : [0, 1, 1, 3, 1, 1].length ≤ n := by
          show 6 ≤ n
          omega
        have hlen2 : [1, -1, 0, 0, 0, -1, 1].length ≤ n + 1 := by
          show 7 ≤ n + 1
          omega
        have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
        rw [h]
        simp [Finset.sum_range_succ] <;> ring
      rw [hrec, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
      push_cast
      omega
  simp only [A047326.P852050438071061080.a, A047326.P10885686397017012037.a, A047326, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthF n, hb n]
