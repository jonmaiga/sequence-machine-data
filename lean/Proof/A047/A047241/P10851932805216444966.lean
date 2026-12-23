import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n²%6+n+1]` -/
theorem A047241.P10851932805216444966.correct : A047241.P10851932805216444966.Spec := by
  have hf_val : ∀ j, P10851932805216444966.f1 j = j + 1 + (j % 6) ^ 2 % 6 := by
    intro j
    have hsq : j ^ 2 % 6 = (j % 6) ^ 2 % 6 := by
      simp [pow_two, Nat.mul_mod]
    simp only [P10851932805216444966.f1, SequenceMachineLib.memo_apply, hsq]
    ring
  have hf_r0 : ∀ j, j % 6 = 0 → P10851932805216444966.f1 j = j + 1 := by
    intro j hj; rw [hf_val, hj]; norm_num <;> omega
  have hf_r1 : ∀ j, j % 6 = 1 → P10851932805216444966.f1 j = j + 2 := by
    intro j hj; rw [hf_val, hj]; norm_num <;> omega
  have hf_r2 : ∀ j, j % 6 = 2 → P10851932805216444966.f1 j = j + 5 := by
    intro j hj; rw [hf_val, hj]; norm_num <;> omega
  have hf_r3 : ∀ j, j % 6 = 3 → P10851932805216444966.f1 j = j + 4 := by
    intro j hj; rw [hf_val, hj]; norm_num <;> omega
  have hf_r4 : ∀ j, j % 6 = 4 → P10851932805216444966.f1 j = j + 5 := by
    intro j hj; rw [hf_val, hj]; norm_num <;> omega
  have hf_r5 : ∀ j, j % 6 = 5 → P10851932805216444966.f1 j = j + 2 := by
    intro j hj; rw [hf_val, hj]; norm_num <;> omega
  have hf_le : ∀ j, P10851932805216444966.f1 j ≤ j + 5 := by
    intro j
    have hlt : j % 6 < 6 := Nat.mod_lt j (by norm_num)
    have hcases : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
    rw [hf_val]
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;> norm_num <;> omega
  have hrec_iff : ∀ j, (∀ l < j, P10851932805216444966.f1 l < P10851932805216444966.f1 j) ↔
      (j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) := by
    intro j
    constructor
    · intro hrec
      by_cases hj0 : j = 0
      · exact Or.inl hj0
      by_cases hj1 : j = 1
      · exact Or.inr (Or.inl hj1)
      by_cases hr2 : j % 6 = 2
      · exact Or.inr (Or.inr (Or.inl hr2))
      by_cases hr4 : j % 6 = 4
      · exact Or.inr (Or.inr (Or.inr hr4))
      have hcases : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 3 ∨ j % 6 = 5 := by
        have hlt : j % 6 < 6 := Nat.mod_lt j (by norm_num)
        omega
      rcases hcases with h | h | h | h
      · have hlt := hrec (j - 2) (by omega)
        have hmod : (j - 2) % 6 = 4 := by omega
        rw [hf_r4 _ hmod, hf_r0 _ h] at hlt
        exfalso; omega
      · have hlt := hrec (j - 3) (by omega)
        have hmod : (j - 3) % 6 = 4 := by omega
        rw [hf_r4 _ hmod, hf_r1 _ h] at hlt
        exfalso; omega
      · have hlt := hrec (j - 1) (by omega)
        have hmod : (j - 1) % 6 = 2 := by omega
        rw [hf_r2 _ hmod, hf_r3 _ h] at hlt
        exfalso; omega
      · have hlt := hrec (j - 1) (by omega)
        have hmod : (j - 1) % 6 = 4 := by omega
        rw [hf_r4 _ hmod, hf_r5 _ h] at hlt
        exfalso; omega
    · intro hj l hl
      rcases hj with rfl | rfl | h | h
      · omega
      · have hl0 : l = 0 := by omega
        subst hl0
        rw [hf_r0 0 (by norm_num), hf_r1 1 (by norm_num)]
        norm_num
      · rw [hf_r2 j h]
        have hle := hf_le l
        omega
      · rw [hf_r4 j h]
        have hle := hf_le l
        omega
  have hP2 : ∀ k, (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 2) := by
    intro k
    refine Or.inr (Or.inr (Or.inl ?_))
    omega
  have hP3neg : ∀ k, ¬ (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 3) := by
    intro k hk
    have hk' : 6 * k + 3 = 0 ∨ 6 * k + 3 = 1 ∨ (6 * k + 3) % 6 = 2 ∨ (6 * k + 3) % 6 = 4 := hk
    rcases hk' with h | h | h | h <;> omega
  have hP4 : ∀ k, (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4) := by
    intro k
    refine Or.inr (Or.inr (Or.inr ?_))
    omega
  have hP5neg : ∀ k, ¬ (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 5) := by
    intro k hk
    have hk' : 6 * k + 5 = 0 ∨ 6 * k + 5 = 1 ∨ (6 * k + 5) % 6 = 2 ∨ (6 * k + 5) % 6 = 4 := hk
    rcases hk' with h | h | h | h <;> omega
  have hP6neg : ∀ k, ¬ (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 6) := by
    intro k hk
    have hk' : 6 * k + 6 = 0 ∨ 6 * k + 6 = 1 ∨ (6 * k + 6) % 6 = 2 ∨ (6 * k + 6) % 6 = 4 := hk
    rcases hk' with h | h | h | h <;> omega
  have hP7neg : ∀ k, ¬ (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 7) := by
    intro k hk
    have hk' : 6 * k + 7 = 0 ∨ 6 * k + 7 = 1 ∨ (6 * k + 7) % 6 = 2 ∨ (6 * k + 7) % 6 = 4 := hk
    rcases hk' with h | h | h | h <;> omega
  have hP8 : ∀ k, (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 8) := by
    intro k
    refine Or.inr (Or.inr (Or.inl ?_))
    omega
  have hP9neg : ∀ k, ¬ (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 9) := by
    intro k hk
    have hk' : 6 * k + 9 = 0 ∨ 6 * k + 9 = 1 ∨ (6 * k + 9) % 6 = 2 ∨ (6 * k + 9) % 6 = 4 := hk
    rcases hk' with h | h | h | h <;> omega
  have hAB : ∀ k, Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 2) = 2 * k + 2 ∧
      Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4) = 2 * k + 3 := by
    intro k
    induction k with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      obtain ⟨ihA, ihB⟩ := ih
      have hc3 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 3) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 2) + 1 := by
        rw [show 6 * k + 3 = (6 * k + 2) + 1 by ring, Nat.count_succ]
        simp [hP2 k]
      have hc4 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 3) := by
        rw [show 6 * k + 4 = (6 * k + 3) + 1 by ring, Nat.count_succ]
        simp [hP3neg k]
      have hc5 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 5) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4) + 1 := by
        rw [show 6 * k + 5 = (6 * k + 4) + 1 by ring, Nat.count_succ]
        simp [hP4 k]
      have hc6 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 6) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 5) := by
        rw [show 6 * k + 6 = (6 * k + 5) + 1 by ring, Nat.count_succ]
        simp [hP5neg k]
      have hc7 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 7) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 6) := by
        rw [show 6 * k + 7 = (6 * k + 6) + 1 by ring, Nat.count_succ]
        simp [hP6neg k]
      have hc8 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 8) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 7) := by
        rw [show 6 * k + 8 = (6 * k + 7) + 1 by ring, Nat.count_succ]
        simp [hP7neg k]
      have hc9 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 9) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 8) + 1 := by
        rw [show 6 * k + 9 = (6 * k + 8) + 1 by ring, Nat.count_succ]
        simp [hP8 k]
      have hc10 : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 10) =
          Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 9) := by
        rw [show 6 * k + 10 = (6 * k + 9) + 1 by ring, Nat.count_succ]
        simp [hP9neg k]
      constructor
      · rw [show 6 * (k + 1) + 2 = 6 * k + 8 by ring, hc8, hc7, hc6, hc5, hc4, hc3, ihA]
        ring
      · rw [show 6 * (k + 1) + 4 = 6 * k + 10 by ring, hc10, hc9, hc8, hc7, hc6, hc5, ihB]
        ring
  have hunb : ∀ a, ∃ b, a < b ∧ (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) b := by
    intro a
    refine ⟨6 * (a + 1) + 2, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
    omega
  have hinf : {j | j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4}.Infinite := by
    intro hfin
    obtain ⟨Bnd, hBnd⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (Bnd + 1)
    have hle : m ≤ Bnd := hBnd hm2
    omega
  have hnth_zero : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 0 = 0 := by
    have hP : (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 0 := Or.inl rfl
    have hC : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 0 = 0 := by simp
    have h1 : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4)
        (Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 0) = 0 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hC] at h1
    exact h1
  have hnth_one : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 1 = 1 := by
    have hP : (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 1 := Or.inr (Or.inl rfl)
    have hC : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 1 = 1 := by decide
    have h1 : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4)
        (Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) 1) = 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hC] at h1
    exact h1
  have hnth_even : ∀ s, 1 ≤ s →
      Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (2 * s) = 6 * s - 4 := by
    intro s hs
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 6 * (k + 1) - 4 = 6 * k + 2 by omega]
    have hP : (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 2) := hP2 k
    have hC : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 2) = 2 * k + 2 :=
      (hAB k).1
    have h1 : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4)
        (Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 2)) = 6 * k + 2 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hC] at h1
    exact h1
  have hnth_odd : ∀ s, 1 ≤ s →
      Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (2 * s + 1) = 6 * s - 2 := by
    intro s hs
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 6 * (k + 1) - 2 = 6 * k + 4 by omega]
    have hP : (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4) := hP4 k
    have hC : Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4) = 2 * k + 3 :=
      (hAB k).2
    have h1 : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4)
        (Nat.count (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) (6 * k + 4)) = 6 * k + 4 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hC] at h1
    exact h1
  have hBstep : ∀ n, 1 ≤ n → A047241.P5476610723129142598.a n =
      (6 * (n + 1) : ℤ) - A047241.P5476610723129142598.a (n - 1) - 8 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have hrec := SequenceMachineLib.rec_of_le [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := n) (by simpa using hn)
    simpa [A047241.P5476610723129142598.a, hlt] using hrec
  have hB0 : A047241.P5476610723129142598.a 0 = 1 := by
    have hrec := SequenceMachineLib.rec_of_lt [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
    simpa [A047241.P5476610723129142598.a] using hrec
  have hBpair : ∀ s, A047241.P5476610723129142598.a (2 * s) = 6 * (s : ℤ) + 1 ∧
      A047241.P5476610723129142598.a (2 * s + 1) = 6 * (s : ℤ) + 3 := by
    intro s
    induction s with
    | zero =>
      constructor
      · simpa using hB0
      · have h1 := hBstep 1 (by norm_num)
        simp [hB0] at h1
        simpa using h1
    | succ s ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have heven_succ : A047241.P5476610723129142598.a (2 * (s + 1)) =
          6 * ((s + 1 : ℕ) : ℤ) + 1 := by
        rw [hBstep (2 * (s + 1)) (by omega), show 2 * (s + 1) - 1 = 2 * s + 1 by omega, ih_odd]
        push_cast
        ring
      have hodd_succ : A047241.P5476610723129142598.a (2 * (s + 1) + 1) =
          6 * ((s + 1 : ℕ) : ℤ) + 3 := by
        rw [hBstep (2 * (s + 1) + 1) (by omega),
          show 2 * (s + 1) + 1 - 1 = 2 * (s + 1) by omega, heven_succ]
        push_cast
        ring
      exact ⟨heven_succ, hodd_succ⟩
  intro n
  have hfun : (fun j => ∀ l < j, P10851932805216444966.f1 l < P10851932805216444966.f1 j) =
      (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) := by
    funext j
    exact propext (hrec_iff j)
  by_cases hn0 : n = 0
  · subst hn0
    have hfval : P10851932805216444966.f1 0 = 1 := by simpa using hf_r0 0 (by norm_num)
    have hBval : A047241.P5476610723129142598.a 0 = 1 := hB0
    simp only [P10851932805216444966.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
      hfun, hnth_zero, hfval, A047241, Nat.add_sub_cancel, hBval]
    norm_num
  by_cases hn1 : n = 1
  · subst hn1
    have hfval : P10851932805216444966.f1 1 = 3 := by simpa using hf_r1 1 (by norm_num)
    have hBval : A047241.P5476610723129142598.a 1 = 3 := by simpa using (hBpair 0).2
    simp only [P10851932805216444966.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
      hfun, hnth_one, hfval, A047241, Nat.add_sub_cancel, hBval]
    norm_num
  rcases Nat.even_or_odd n with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs1 : 1 ≤ s := by omega
    have hn_eq : n = 2 * s := by omega
    have hidx : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) n = 6 * s - 4 := by
      rw [hn_eq]; exact hnth_even s hs1
    have hfval : P10851932805216444966.f1 (6 * s - 4) = 6 * s + 1 := by
      have h := hf_r2 (6 * s - 4) (by omega)
      omega
    have hBval : A047241.P5476610723129142598.a n = 6 * (s : ℤ) + 1 := by
      rw [hn_eq]; exact (hBpair s).1
    simp only [P10851932805216444966.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
      hfun, hidx, hfval, A047241, Nat.add_sub_cancel, hBval]
    push_cast
    ring
  · have hs1 : 1 ≤ s := by omega
    have hidx : Nat.nth (fun j => j = 0 ∨ j = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) n = 6 * s - 2 := by
      rw [hs]; exact hnth_odd s hs1
    have hfval : P10851932805216444966.f1 (6 * s - 2) = 6 * s + 3 := by
      have h := hf_r4 (6 * s - 2) (by omega)
      omega
    have hBval : A047241.P5476610723129142598.a n = 6 * (s : ℤ) + 3 := by
      rw [hs]; exact (hBpair s).2
    simp only [P10851932805216444966.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
      hfun, hidx, hfval, A047241, Nat.add_sub_cancel, hBval]
    push_cast
    ring
