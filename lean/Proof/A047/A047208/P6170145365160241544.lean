import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+2-((n+2)%5)!]` -/
theorem A047208.P6170145365160241544.correct : A047208.P6170145365160241544.Spec := by
  have hf_mod0 : ∀ j, j % 5 = 0 → P6170145365160241544.f1 j = (j : ℤ) := by
    intro j hj
    have hm : (j + 2) % 5 = 2 := by omega
    have hfact : Nat.factorial ((j + 2) % 5) = 2 := by
      rw [hm]
      decide
    simp only [P6170145365160241544.f1, SequenceMachineLib.memo_apply, hfact]
    push_cast
    ring
  have hf_mod1 : ∀ j, j % 5 = 1 → P6170145365160241544.f1 j = (j : ℤ) - 4 := by
    intro j hj
    have hm : (j + 2) % 5 = 3 := by omega
    have hfact : Nat.factorial ((j + 2) % 5) = 6 := by
      rw [hm]
      decide
    simp only [P6170145365160241544.f1, SequenceMachineLib.memo_apply, hfact]
    push_cast
    ring
  have hf_mod2 : ∀ j, j % 5 = 2 → P6170145365160241544.f1 j = (j : ℤ) - 22 := by
    intro j hj
    have hm : (j + 2) % 5 = 4 := by omega
    have hfact : Nat.factorial ((j + 2) % 5) = 24 := by
      rw [hm]
      decide
    simp only [P6170145365160241544.f1, SequenceMachineLib.memo_apply, hfact]
    push_cast
    ring
  have hf_mod3 : ∀ j, j % 5 = 3 → P6170145365160241544.f1 j = (j : ℤ) + 1 := by
    intro j hj
    have hm : (j + 2) % 5 = 0 := by omega
    have hfact : Nat.factorial ((j + 2) % 5) = 1 := by
      rw [hm]
      decide
    simp only [P6170145365160241544.f1, SequenceMachineLib.memo_apply, hfact]
    push_cast
    ring
  have hf_mod4 : ∀ j, j % 5 = 4 → P6170145365160241544.f1 j = (j : ℤ) + 1 := by
    intro j hj
    have hm : (j + 2) % 5 = 1 := by omega
    have hfact : Nat.factorial ((j + 2) % 5) = 1 := by
      rw [hm]
      decide
    simp only [P6170145365160241544.f1, SequenceMachineLib.memo_apply, hfact]
    push_cast
    ring
  have hf_le : ∀ j, P6170145365160241544.f1 j ≤ (j : ℤ) + 1 := by
    intro j
    have hpos : 0 < Nat.factorial ((j + 2) % 5) := Nat.factorial_pos _
    have hcast : (0 : ℤ) < (Nat.factorial ((j + 2) % 5) : ℤ) := by
      exact_mod_cast hpos
    simp only [P6170145365160241544.f1, SequenceMachineLib.memo_apply]
    push_cast
    omega
  have hrec_iff : ∀ j, (∀ l < j, P6170145365160241544.f1 l < P6170145365160241544.f1 j) ↔
      (j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) := by
    intro j
    constructor
    · intro hrec
      by_contra hnot
      have hj0 : j ≠ 0 := fun hj => hnot (Or.inl hj)
      have hj3 : j % 5 ≠ 3 := fun hj => hnot (Or.inr (Or.inl hj))
      have hj4 : j % 5 ≠ 4 := fun hj => hnot (Or.inr (Or.inr hj))
      have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 := by
        have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
        omega
      have hjpos : 0 < j := by omega
      have hlt := hrec (j - 1) (by omega)
      rcases hcases with hm | hm | hm
      · have hprev : (j - 1) % 5 = 4 := by omega
        rw [hf_mod4 (j - 1) hprev, hf_mod0 j hm] at hlt
        omega
      · have hprev : (j - 1) % 5 = 0 := by omega
        rw [hf_mod0 (j - 1) hprev, hf_mod1 j hm] at hlt
        omega
      · have hprev : (j - 1) % 5 = 1 := by omega
        rw [hf_mod1 (j - 1) hprev, hf_mod2 j hm] at hlt
        omega
    · intro hq l hl
      rcases hq with rfl | hm | hm
      · exact absurd hl (Nat.not_lt_zero l)
      · have hle := hf_le l
        have hltz : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
        rw [hf_mod3 j hm]
        omega
      · have hle := hf_le l
        have hltz : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
        rw [hf_mod4 j hm]
        omega
  have hb0 : P14497428806713299572.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (n := 0) (by simp)
    simpa [P14497428806713299572.a] using h
  have hb1 : P14497428806713299572.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (n := 1) (by simp)
    simpa [P14497428806713299572.a] using h
  have hb_step : ∀ m, 2 ≤ m → P14497428806713299572.a m = P14497428806713299572.a (m - 2) + 5 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (n := m) (by simpa using hm)
    have hlt : m - 2 < m := by omega
    simp only [P14497428806713299572.a]
    rw [h]
    simp [hlt]
  have hb_even : ∀ k, P14497428806713299572.a (2 * k) = 5 * k := by
    intro k
    induction k with
    | zero => simp [hb0]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hb_step (2 * k + 2) (by omega),
        show 2 * k + 2 - 2 = 2 * k by omega, ih]
      ring
  have hb_odd : ∀ k, P14497428806713299572.a (2 * k + 1) = 5 * k + 4 := by
    intro k
    induction k with
    | zero => simp [hb1]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, hb_step (2 * k + 3) (by omega),
        show 2 * k + 3 - 2 = 2 * k + 1 by omega, ih]
      ring
  have hq3 : ∀ k, (5 * k + 3 = 0 ∨ (5 * k + 3) % 5 = 3 ∨ (5 * k + 3) % 5 = 4) := by
    intro k
    exact Or.inr (Or.inl (by omega))
  have hq4 : ∀ k, (5 * k + 4 = 0 ∨ (5 * k + 4) % 5 = 3 ∨ (5 * k + 4) % 5 = 4) := by
    intro k
    exact Or.inr (Or.inr (by omega))
  have hq5 : ∀ k, ¬ (5 * k + 5 = 0 ∨ (5 * k + 5) % 5 = 3 ∨ (5 * k + 5) % 5 = 4) := by
    intro k hk
    rcases hk with h | h | h <;> omega
  have hq6 : ∀ k, ¬ (5 * k + 6 = 0 ∨ (5 * k + 6) % 5 = 3 ∨ (5 * k + 6) % 5 = 4) := by
    intro k hk
    rcases hk with h | h | h <;> omega
  have hq7 : ∀ k, ¬ (5 * k + 7 = 0 ∨ (5 * k + 7) % 5 = 3 ∨ (5 * k + 7) % 5 = 4) := by
    intro k hk
    rcases hk with h | h | h <;> omega
  have hcount_one : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ]
    simp
  have hcount_two : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, Nat.count_succ, hcount_one]
    simp
  have hcount_three : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) 3 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.count_succ, hcount_two]
    simp
  have hcount5k3 : ∀ k, Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 3) = 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      show Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) 3 = 1
      exact hcount_three
    | succ k ih =>
      have s1 : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 4) = 2 * k + 2 := by
        rw [show 5 * k + 4 = (5 * k + 3) + 1 by ring, Nat.count_succ, if_pos (hq3 k), ih]
      have s2 : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 5) = 2 * k + 3 := by
        rw [show 5 * k + 5 = (5 * k + 4) + 1 by ring, Nat.count_succ, if_pos (hq4 k), s1]
      have s3 : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 6) = 2 * k + 3 := by
        rw [show 5 * k + 6 = (5 * k + 5) + 1 by ring, Nat.count_succ, if_neg (hq5 k), s2]
      have s4 : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 7) = 2 * k + 3 := by
        rw [show 5 * k + 7 = (5 * k + 6) + 1 by ring, Nat.count_succ, if_neg (hq6 k), s3]
      have s5 : Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 8) = 2 * k + 3 := by
        rw [show 5 * k + 8 = (5 * k + 7) + 1 by ring, Nat.count_succ, if_neg (hq7 k), s4]
      rw [show 5 * (k + 1) + 3 = 5 * k + 8 by ring, s5]
      ring
  have hcount5k4 : ∀ k, Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (5 * k + 4) = 2 * k + 2 := by
    intro k
    rw [show 5 * k + 4 = (5 * k + 3) + 1 by ring, Nat.count_succ, if_pos (hq3 k), hcount5k3 k]
  have hunb : ∀ a, ∃ b, a < b ∧ (b = 0 ∨ b % 5 = 3 ∨ b % 5 = 4) := by
    intro a
    exact ⟨5 * (a + 1) + 3, by omega, Or.inr (Or.inl (by omega))⟩
  have hinf : {j | j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm2
    omega
  have hnth_of_count : ∀ c m, (c = 0 ∨ c % 5 = 3 ∨ c % 5 = 4) →
      Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) c = m →
      Nat.nth (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) m = c := by
    intro c m hc hcnt
    have h : Nat.nth (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4)
        (Nat.count (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) c) = c := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcnt] at h
    exact h
  have hfun : (fun j => ∀ l < j, P6170145365160241544.f1 l < P6170145365160241544.f1 j) =
      (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) := by
    funext j
    exact propext (hrec_iff j)
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P6170145365160241544.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, A047208, hn1]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases k with _ | k
    · have hn : n = 0 := by omega
      rw [hn]
      have hnth : Nat.nth (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) 0 = 0 :=
        hnth_of_count 0 0 (Or.inl rfl) (by simp)
      rw [hnth, hf_mod0 0 (by norm_num), hb0]
    · have hn : n = 2 * k + 2 := by omega
      rw [hn]
      have hnth : Nat.nth (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (2 * k + 2) = 5 * k + 4 :=
        hnth_of_count (5 * k + 4) (2 * k + 2) (hq4 k) (hcount5k4 k)
      rw [hnth, hf_mod4 (5 * k + 4) (by omega), show 2 * k + 2 = 2 * (k + 1) by ring, hb_even (k + 1)]
      push_cast
      ring
  · have hn : n = 2 * k + 1 := hk
    rw [hn]
    have hnth : Nat.nth (fun j => j = 0 ∨ j % 5 = 3 ∨ j % 5 = 4) (2 * k + 1) = 5 * k + 3 :=
      hnth_of_count (5 * k + 3) (2 * k + 1) (hq3 k) (hcount5k3 k)
    rw [hnth, hf_mod3 (5 * k + 3) (by omega), hb_odd k]
    push_cast
    ring
