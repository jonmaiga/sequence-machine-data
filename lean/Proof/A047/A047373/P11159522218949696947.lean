import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047382(n+1)-1]` -/
theorem A047373.P11159522218949696947.correct : A047373.P11159522218949696947.Spec := by
  classical
  have hb0 : A047382.P7666088455482329540.a 0 = 0 := by
    simp only [A047382.P7666088455482329540.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb_succ : ∀ n, A047382.P7666088455482329540.a (n + 1) =
      7 * (n : ℤ) + 5 - A047382.P7666088455482329540.a n := by
    intro n
    simp only [A047382.P7666088455482329540.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by show 1 ≤ n + 1; omega)]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hb_pair : ∀ k, A047382.P7666088455482329540.a (2 * k) = 7 * (k : ℤ) ∧
      A047382.P7666088455482329540.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hb0, ?_⟩
      have h := hb_succ 0
      rw [hb0] at h
      simpa using h
    | succ k ih =>
      obtain ⟨h0, h1⟩ := ih
      have hev : A047382.P7666088455482329540.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hb_succ, h1]
        push_cast
        ring
      have hodd : A047382.P7666088455482329540.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega, hb_succ, hev]
        push_cast
        ring
      exact ⟨hev, hodd⟩
  have hc0 : A047373.P12421009453321775014.a 0 = 0 := by
    simp only [A047373.P12421009453321775014.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hc1 : A047373.P12421009453321775014.a 1 = 1 := by
    simp only [A047373.P12421009453321775014.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hc2 : A047373.P12421009453321775014.a 2 = 2 := by
    simp only [A047373.P12421009453321775014.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hc3 : A047373.P12421009453321775014.a 3 = 3 := by
    simp only [A047373.P12421009453321775014.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hc4 : A047373.P12421009453321775014.a 4 = 5 := by
    simp only [A047373.P12421009453321775014.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hc5 : ∀ n, A047373.P12421009453321775014.a (n + 5) =
      A047373.P12421009453321775014.a n + 7 := by
    intro n
    simp only [A047373.P12421009453321775014.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by show 5 ≤ n + 5; omega)]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show n < n + 5 by omega)]
  have hc_form : ∀ k,
      A047373.P12421009453321775014.a (5 * k) = 7 * k ∧
      A047373.P12421009453321775014.a (5 * k + 1) = 7 * k + 1 ∧
      A047373.P12421009453321775014.a (5 * k + 2) = 7 * k + 2 ∧
      A047373.P12421009453321775014.a (5 * k + 3) = 7 * k + 3 ∧
      A047373.P12421009453321775014.a (5 * k + 4) = 7 * k + 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hc0, by simpa using hc1, by simpa using hc2,
        by simpa using hc3, by simpa using hc4⟩
    | succ k ih =>
      obtain ⟨h0, h1, h2, h3, h4⟩ := ih
      have g0 : A047373.P12421009453321775014.a (5 * (k + 1)) = 7 * (k + 1) := by
        rw [show 5 * (k + 1) = 5 * k + 5 by omega, hc5, h0]
        ring
      have g1 : A047373.P12421009453321775014.a (5 * (k + 1) + 1) = 7 * (k + 1) + 1 := by
        rw [show 5 * (k + 1) + 1 = (5 * k + 1) + 5 by omega, hc5, h1]
        ring
      have g2 : A047373.P12421009453321775014.a (5 * (k + 1) + 2) = 7 * (k + 1) + 2 := by
        rw [show 5 * (k + 1) + 2 = (5 * k + 2) + 5 by omega, hc5, h2]
        ring
      have g3 : A047373.P12421009453321775014.a (5 * (k + 1) + 3) = 7 * (k + 1) + 3 := by
        rw [show 5 * (k + 1) + 3 = (5 * k + 3) + 5 by omega, hc5, h3]
        ring
      have g4 : A047373.P12421009453321775014.a (5 * (k + 1) + 4) = 7 * (k + 1) + 5 := by
        rw [show 5 * (k + 1) + 4 = (5 * k + 4) + 5 by omega, hc5, h4]
        ring
      exact ⟨g0, g1, g2, g3, g4⟩
  have hf1 : ∀ j, P11159522218949696947.f1 j =
      A047382.P7666088455482329540.a j - 1 := by
    intro j
    simp [P11159522218949696947.f1, A047382]
  have hp_iff : ∀ x : ℕ, (∀ j, P11159522218949696947.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        obtain ⟨k, hk⟩ : ∃ k, x = 7 * k + 4 := ⟨x / 7, by omega⟩
        apply h (2 * k + 1)
        rw [hf1, (hb_pair k).2, hk]
        push_cast
        ring
      · intro hx
        obtain ⟨k, hk⟩ : ∃ k, x = 7 * k + 6 := ⟨x / 7, by omega⟩
        apply h (2 * (k + 1))
        rw [hf1, (hb_pair (k + 1)).1, hk]
        push_cast
        ring
    · rintro ⟨h4, h6⟩ j hj
      obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · rw [hf1, hk, (hb_pair k).1] at hj
        by_cases hk0 : k = 0
        · subst hk0
          omega
        · have hnat : x + 1 = 7 * k := by
            have hz : ((x + 1 : ℕ) : ℤ) = ((7 * k : ℕ) : ℤ) := by
              push_cast
              omega
            exact_mod_cast hz
          apply h6
          omega
      · rw [hf1, hk, (hb_pair k).2] at hj
        have hnat : x = 7 * k + 4 := by
          have hz : ((7 * k + 4 : ℕ) : ℤ) = (x : ℤ) := by
            push_cast
            omega
          have hnat : 7 * k + 4 = x := by exact_mod_cast hz
          omega
        apply h4
        omega
  have hc_mod : ∀ n, A047373.P12421009453321775014.a n % 7 ≠ 4 ∧
      A047373.P12421009453321775014.a n % 7 ≠ 6 := by
    intro n
    obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r :=
      ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [hn]
    obtain ⟨h0, h1, h2, h3, h4⟩ := hc_form k
    interval_cases r <;> simp [h0, h1, h2, h3, h4] <;> omega
  have hP_c : ∀ n, ∀ j, P11159522218949696947.f1 j ≠
      ((A047373.P12421009453321775014.a n : ℕ) : ℤ) :=
    fun n => (hp_iff (A047373.P12421009453321775014.a n)).mpr (hc_mod n)
  have hstep : ∀ n,
      A047373.P12421009453321775014.a (n + 1) =
        A047373.P12421009453321775014.a n + 1 ∨
      (A047373.P12421009453321775014.a (n + 1) =
        A047373.P12421009453321775014.a n + 2 ∧
       ¬ ∀ j, P11159522218949696947.f1 j ≠
          ((A047373.P12421009453321775014.a n + 1 : ℕ) : ℤ)) := by
    intro n
    obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r :=
      ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [hn]
    obtain ⟨h0, h1, h2, h3, h4⟩ := hc_form k
    interval_cases r
    · left
      have e1 : A047373.P12421009453321775014.a (5 * k + 0 + 1) = 7 * k + 1 := by
        rw [show 5 * k + 0 + 1 = 5 * k + 1 by omega, h1]
      have e2 : A047373.P12421009453321775014.a (5 * k + 0) = 7 * k := by
        rw [show 5 * k + 0 = 5 * k by omega, h0]
      omega
    · left
      have e1 : A047373.P12421009453321775014.a (5 * k + 1 + 1) = 7 * k + 2 := by
        rw [show 5 * k + 1 + 1 = 5 * k + 2 by omega, h2]
      omega
    · left
      have e1 : A047373.P12421009453321775014.a (5 * k + 2 + 1) = 7 * k + 3 := by
        rw [show 5 * k + 2 + 1 = 5 * k + 3 by omega, h3]
      omega
    · right
      refine ⟨?_, ?_⟩
      · have e1 : A047373.P12421009453321775014.a (5 * k + 3 + 1) = 7 * k + 5 := by
          rw [show 5 * k + 3 + 1 = 5 * k + 4 by omega, h4]
        omega
      · intro hP
        have hm := ((hp_iff _).mp hP).1
        rw [h3] at hm
        omega
    · right
      refine ⟨?_, ?_⟩
      · have e1 : A047373.P12421009453321775014.a (5 * k + 4 + 1) = 7 * k + 7 := by
          rw [show 5 * k + 4 + 1 = 5 * (k + 1) by omega, (hc_form (k + 1)).1]
          ring
        omega
      · intro hP
        have hm := ((hp_iff _).mp hP).2
        rw [h4] at hm
        omega
  have hcount : ∀ n, Nat.count (fun x : ℕ => ∀ j,
      P11159522218949696947.f1 j ≠ (x : ℤ))
      (A047373.P12421009453321775014.a n) = n := by
    intro n
    induction n with
    | zero =>
      simp [hc0]
    | succ n ih =>
      rcases hstep n with h1 | ⟨h1, hnot⟩
      · have ht : ∀ j, P11159522218949696947.f1 j ≠
            ((A047373.P12421009453321775014.a n : ℕ) : ℤ) := hP_c n
        rw [h1, Nat.count_succ, ih, if_pos ht]
      · have ht : ∀ j, P11159522218949696947.f1 j ≠
            ((A047373.P12421009453321775014.a n : ℕ) : ℤ) := hP_c n
        have ht2 : ¬ ∀ j, P11159522218949696947.f1 j ≠
            ((A047373.P12421009453321775014.a n + 1 : ℕ) : ℤ) := hnot
        rw [h1, show A047373.P12421009453321775014.a n + 2 =
            (A047373.P12421009453321775014.a n + 1) + 1 by omega,
          Nat.count_succ, Nat.count_succ, ih, if_pos ht, if_neg ht2]
  have hn_eq : ∀ n, Nat.nth (fun x : ℕ => ∀ j,
      P11159522218949696947.f1 j ≠ (x : ℤ)) n =
      A047373.P12421009453321775014.a n := by
    intro n
    have h : Nat.nth (fun x : ℕ => ∀ j, P11159522218949696947.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j, P11159522218949696947.f1 j ≠ (x : ℤ))
          (A047373.P12421009453321775014.a n)) =
        A047373.P12421009453321775014.a n :=
      Nat.nth_count (hP_c n)
    rwa [hcount n] at h
  intro n
  have ha : P11159522218949696947.a n =
      A047373.P12421009453321775014.a n := by
    simp only [P11159522218949696947.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hn_eq n
  have hA : A047373 (n + 1) =
      ((A047373.P12421009453321775014.a n : ℕ) : ℤ) := by
    simp [A047373]
  rw [hA, ha]
