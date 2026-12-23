import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[7-a(n-1)]]` with `a(0)=-2, a(1)=-1, a(2)=-7, a(3)=-4, a(4)=0, a(5)=-1, a(6)=-1, a(7)=0, a(8)=1, a(9)=1` -/
theorem A047369.P2551887651389355645.correct : A047369.P2551887651389355645.Spec := by
  classical
  have hf2_0 : P2551887651389355645.f2 0 = -2 := by
    have h0 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 0) (by simp)
    unfold P2551887651389355645.f2
    rw [h0]
    simp
  have hf2_1 : P2551887651389355645.f2 1 = -1 := by
    have h1 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 1) (by simp)
    unfold P2551887651389355645.f2
    rw [h1]
    simp
  have hf2_2 : P2551887651389355645.f2 2 = -7 := by
    have h2 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 2) (by simp)
    unfold P2551887651389355645.f2
    rw [h2]
    simp
  have hf2_3 : P2551887651389355645.f2 3 = -4 := by
    have h3 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 3) (by simp)
    unfold P2551887651389355645.f2
    rw [h3]
    simp
  have hf2_4 : P2551887651389355645.f2 4 = 0 := by
    have h4 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 4) (by simp)
    unfold P2551887651389355645.f2
    rw [h4]
    simp
  have hf2_5 : P2551887651389355645.f2 5 = -1 := by
    have h5 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 5) (by simp)
    unfold P2551887651389355645.f2
    rw [h5]
    simp
  have hf2_6 : P2551887651389355645.f2 6 = -1 := by
    have h6 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 6) (by simp)
    unfold P2551887651389355645.f2
    rw [h6]
    simp
  have hf2_7 : P2551887651389355645.f2 7 = 0 := by
    have h7 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 7) (by simp)
    unfold P2551887651389355645.f2
    rw [h7]
    simp
  have hf2_8 : P2551887651389355645.f2 8 = 1 := by
    have h8 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 8) (by simp)
    unfold P2551887651389355645.f2
    rw [h8]
    simp
  have hf2_9 : P2551887651389355645.f2 9 = 1 := by
    have h9 := SequenceMachineLib.rec_of_lt ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 9) (by simp)
    unfold P2551887651389355645.f2
    rw [h9]
    simp
  have hf2_step_add : ∀ n, P2551887651389355645.f2 (n + 10) = 7 - P2551887651389355645.f2 (n + 9) := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([-2, -1, -7, -4, 0, -1, -1, 0, 1, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := n + 10) (by
      simp only [List.length_cons, List.length_nil]
      omega)
    unfold P2551887651389355645.f2
    rw [hrec]
    simp
  have hf2_10 : P2551887651389355645.f2 10 = 6 := by
    have h := hf2_step_add 0
    simpa [hf2_9] using h
  have hf2_11 : P2551887651389355645.f2 11 = 1 := by
    have h := hf2_step_add 1
    simpa [hf2_10] using h
  have hf2_pair : ∀ k, P2551887651389355645.f2 (10 + 2 * k) = 6 ∧ P2551887651389355645.f2 (11 + 2 * k) = 1 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using hf2_10, by simpa using hf2_11⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hfirst : P2551887651389355645.f2 (10 + 2 * (k + 1)) = 6 := by
        have h := hf2_step_add (2 + 2 * k)
        rw [show 2 + 2 * k + 10 = 10 + 2 * (k + 1) by ring, show 2 + 2 * k + 9 = 11 + 2 * k by ring, ih2] at h
        simpa using h
      have hsecond : P2551887651389355645.f2 (11 + 2 * (k + 1)) = 1 := by
        have h := hf2_step_add (3 + 2 * k)
        rw [show 3 + 2 * k + 10 = 11 + 2 * (k + 1) by ring, show 3 + 2 * k + 9 = 10 + 2 * (k + 1) by ring, hfirst] at h
        simpa using h
      exact ⟨hfirst, hsecond⟩
  have hf1_eqn : ∀ n, P2551887651389355645.f1 n = ∑ j ∈ Finset.range (n + 1), P2551887651389355645.f2 j := by
    intro n
    unfold P2551887651389355645.f1
    simp only [SequenceMachineLib.memo_apply]
  have hf1_zero : P2551887651389355645.f1 0 = P2551887651389355645.f2 0 := by
    rw [hf1_eqn]
    simp
  have hf1_succ : ∀ n, P2551887651389355645.f1 (n + 1) = P2551887651389355645.f1 n + P2551887651389355645.f2 (n + 1) := by
    intro n
    rw [hf1_eqn (n + 1), Finset.sum_range_succ, ← hf1_eqn n]
  have hf1_0v : P2551887651389355645.f1 0 = -2 := by
    rw [hf1_zero, hf2_0]
  have hf1_1v : P2551887651389355645.f1 1 = -3 := by
    have h := hf1_succ 0
    simpa [hf1_0v, hf2_1] using h
  have hf1_2v : P2551887651389355645.f1 2 = -10 := by
    have h := hf1_succ 1
    simpa [hf1_1v, hf2_2] using h
  have hf1_3v : P2551887651389355645.f1 3 = -14 := by
    have h := hf1_succ 2
    simpa [hf1_2v, hf2_3] using h
  have hf1_4v : P2551887651389355645.f1 4 = -14 := by
    have h := hf1_succ 3
    simpa [hf1_3v, hf2_4] using h
  have hf1_5v : P2551887651389355645.f1 5 = -15 := by
    have h := hf1_succ 4
    simpa [hf1_4v, hf2_5] using h
  have hf1_6v : P2551887651389355645.f1 6 = -16 := by
    have h := hf1_succ 5
    simpa [hf1_5v, hf2_6] using h
  have hf1_7v : P2551887651389355645.f1 7 = -16 := by
    have h := hf1_succ 6
    simpa [hf1_6v, hf2_7] using h
  have hf1_8v : P2551887651389355645.f1 8 = -15 := by
    have h := hf1_succ 7
    simpa [hf1_7v, hf2_8] using h
  have hf1_9v : P2551887651389355645.f1 9 = -14 := by
    have h := hf1_succ 8
    simpa [hf1_8v, hf2_9] using h
  have hf1_neg : ∀ j, j < 9 → P2551887651389355645.f1 j < 0 := by
    intro j hj
    interval_cases j <;> norm_num [hf1_0v, hf1_1v, hf1_2v, hf1_3v, hf1_4v, hf1_5v, hf1_6v, hf1_7v, hf1_8v]
  have hf1_pair : ∀ k, P2551887651389355645.f1 (9 + 2 * k) = -14 + 7 * (k : ℤ) ∧ P2551887651389355645.f1 (10 + 2 * k) = -8 + 7 * (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hf1_9v, ?_⟩
      have h := hf1_succ 9
      simpa [hf1_9v, hf2_10] using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hfirst : P2551887651389355645.f1 (9 + 2 * (k + 1)) = -14 + 7 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 9 + 2 * (k + 1) = (10 + 2 * k) + 1 by ring, hf1_succ, show (10 + 2 * k) + 1 = 11 + 2 * k by ring, ih2, (hf2_pair k).2]
        push_cast
        ring
      have hsecond : P2551887651389355645.f1 (10 + 2 * (k + 1)) = -8 + 7 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 10 + 2 * (k + 1) = (11 + 2 * k) + 1 by ring, hf1_succ, show (11 + 2 * k) + 1 = 10 + 2 * (k + 1) by ring, (hf2_pair (k + 1)).1, show 11 + 2 * k = 9 + 2 * (k + 1) by ring, hfirst]
        push_cast
        ring
      exact ⟨hfirst, hsecond⟩
  have hkey : ∀ x : ℕ, (∃ j, P2551887651389355645.f1 j = (x : ℤ)) ↔ x % 7 = 0 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      rcases lt_or_ge j 9 with hj9 | hj9
      · have hneg := hf1_neg j hj9
        omega
      · have hex : ∃ k, j = 9 + 2 * k ∨ j = 10 + 2 * k := by
          use (j - 9) / 2
          omega
        rcases hex with ⟨k, rfl | rfl⟩
        · rw [(hf1_pair k).1] at hj
          left
          omega
        · rw [(hf1_pair k).2] at hj
          right
          omega
    · intro hx
      rcases hx with hx | hx
      · use 9 + 2 * (x / 7 + 2)
        rw [(hf1_pair _).1]
        omega
      · use 10 + 2 * (x / 7 + 2)
        rw [(hf1_pair _).2]
        omega
  have hp_iff : ∀ x : ℕ, (∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) ↔ ¬ (x % 7 = 0 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro h hx
      obtain ⟨j, hj⟩ := (hkey x).mpr hx
      exact h j hj
    · intro h j hj
      exact h ((hkey x).mp ⟨j, hj⟩)
  have hp_of : ∀ {x : ℕ}, x % 7 ≠ 0 → x % 7 ≠ 6 → ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ) := by
    intro x hx0 hx6
    exact (hp_iff x).mpr (not_or.mpr ⟨hx0, hx6⟩)
  have hnp_of : ∀ {x : ℕ}, x % 7 = 0 ∨ x % 7 = 6 → ¬ ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ) := by
    intro x hx h
    exact (hp_iff x).mp h hx
  have hb_mod : ∀ n : ℕ, (n + 1 + 2 * (n / 5)) % 7 = n % 5 + 1 := by
    intro n
    omega
  have hpb : ∀ n : ℕ, ∀ j, P2551887651389355645.f1 j ≠ ((n + 1 + 2 * (n / 5) : ℕ) : ℤ) := by
    intro n
    apply hp_of
    · rw [hb_mod n]
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
    · rw [hb_mod n]
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
  have hcount : ∀ n : ℕ, Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) (n + 1 + 2 * (n / 5)) = n := by
    intro n
    induction n with
    | zero =>
      have hp0 : ¬ ∀ j, P2551887651389355645.f1 j ≠ ((0 : ℕ) : ℤ) := hnp_of (by norm_num)
      show Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) (0 + 1) = 0
      rw [Nat.count_succ, if_neg hp0]
      simp
    | succ n ih =>
      by_cases hr : n % 5 = 4
      · have hb_mod_n : (n + 1 + 2 * (n / 5)) % 7 = 5 := by
          have hb := hb_mod n
          omega
        have hb1 : n + 1 + 1 + 2 * ((n + 1) / 5) = (n + 1 + 2 * (n / 5)) + 3 := by omega
        have hpmid1 : ¬ ∀ j, P2551887651389355645.f1 j ≠ (((n + 1 + 2 * (n / 5)) + 1 : ℕ) : ℤ) := by
          apply hnp_of
          omega
        have hpmid2 : ¬ ∀ j, P2551887651389355645.f1 j ≠ (((n + 1 + 2 * (n / 5)) + 2 : ℕ) : ℤ) := by
          apply hnp_of
          omega
        rw [hb1]
        have step3 : Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) ((n + 1 + 2 * (n / 5)) + 3) = Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) ((n + 1 + 2 * (n / 5)) + 2) := by
          rw [show (n + 1 + 2 * (n / 5)) + 3 = ((n + 1 + 2 * (n / 5)) + 2) + 1 by ring, Nat.count_succ, if_neg hpmid2, add_zero]
        have step2 : Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) ((n + 1 + 2 * (n / 5)) + 2) = Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) ((n + 1 + 2 * (n / 5)) + 1) := by
          rw [show (n + 1 + 2 * (n / 5)) + 2 = ((n + 1 + 2 * (n / 5)) + 1) + 1 by ring, Nat.count_succ, if_neg hpmid1, add_zero]
        have step1 : Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) ((n + 1 + 2 * (n / 5)) + 1) = Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) (n + 1 + 2 * (n / 5)) + 1 := by
          rw [Nat.count_succ, if_pos (hpb n)]
        rw [step3, step2, step1, ih]
      · have hb1 : n + 1 + 1 + 2 * ((n + 1) / 5) = (n + 1 + 2 * (n / 5)) + 1 := by omega
        rw [hb1, Nat.count_succ, if_pos (hpb n), ih]
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) n = n + 1 + 2 * (n / 5) := by
    intro n
    have h0 : Nat.nth (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) (Nat.count (fun x : ℕ => ∀ j, P2551887651389355645.f1 j ≠ (x : ℤ)) (n + 1 + 2 * (n / 5))) = n + 1 + 2 * (n / 5) := Nat.nth_count (hpb n)
    rw [hcount n] at h0
    exact h0
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 5⌋ = ((n / 5 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    push_cast
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5), div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
    constructor
    · exact_mod_cast Nat.div_mul_le_self n 5
    · have h : n < ((n / 5) + 1) * 5 := by omega
      exact_mod_cast h
  have htarget : ∀ n : ℕ, A047369 (n + 1) = ((n + 1 + 2 * (n / 5) : ℕ) : ℤ) := by
    intro n
    unfold A047369
    rw [show n + 1 - 1 = n by omega]
    unfold A047369.P276909241574497612.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hfloor n]
    push_cast
    ring
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q], p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  intro n
  rw [htarget n]
  congr 1
  unfold P2551887651389355645.a
  simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  exact (nth_congr rfl n).trans (hnth n)
