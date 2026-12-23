import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047277(n+1)]` -/
theorem A047366.P6198932380314789868.correct : A047366.P6198932380314789868.Spec := by
  classical
  have hb_rec : ∀ n : ℕ, 4 ≤ n →
      A047277.P1341365108916588062.a n =
        A047277.P1341365108916588062.a (n - 1) +
        A047277.P1341365108916588062.a (n - 3) -
        A047277.P1341365108916588062.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn)
    simp only [A047277.P1341365108916588062.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hc_rec : ∀ n : ℕ, 5 ≤ n →
      A047366.P18253139428526097178.a n =
        A047366.P18253139428526097178.a (n - 1) +
        A047366.P18253139428526097178.a (n - 4) -
        A047366.P18253139428526097178.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simpa using hn)
    simp only [A047366.P18253139428526097178.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hb0 : A047277.P1341365108916588062.a 0 = 0 := by
    simpa [A047277.P1341365108916588062.a] using
      SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 0 < [0, 2, 6, 7].length by norm_num)
  have hb1 : A047277.P1341365108916588062.a 1 = 2 := by
    simpa [A047277.P1341365108916588062.a] using
      SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 1 < [0, 2, 6, 7].length by norm_num)
  have hb2 : A047277.P1341365108916588062.a 2 = 6 := by
    simpa [A047277.P1341365108916588062.a] using
      SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 2 < [0, 2, 6, 7].length by norm_num)
  have hb3 : A047277.P1341365108916588062.a 3 = 7 := by
    simpa [A047277.P1341365108916588062.a] using
      SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 3 < [0, 2, 6, 7].length by norm_num)
  have hb4 : A047277.P1341365108916588062.a 4 = 9 := by
    have h := hb_rec 4 (by norm_num)
    norm_num [hb0, hb1, hb3] at h
    exact h
  have hb5 : A047277.P1341365108916588062.a 5 = 13 := by
    have h := hb_rec 5 (by norm_num)
    norm_num [hb1, hb2, hb4] at h
    exact h
  have hc0 : A047366.P18253139428526097178.a 0 = 1 := by
    simpa [A047366.P18253139428526097178.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 0 < [1, 3, 4, 5, 8].length by norm_num)
  have hc1 : A047366.P18253139428526097178.a 1 = 3 := by
    simpa [A047366.P18253139428526097178.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 1 < [1, 3, 4, 5, 8].length by norm_num)
  have hc2 : A047366.P18253139428526097178.a 2 = 4 := by
    simpa [A047366.P18253139428526097178.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 2 < [1, 3, 4, 5, 8].length by norm_num)
  have hc3 : A047366.P18253139428526097178.a 3 = 5 := by
    simpa [A047366.P18253139428526097178.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 3 < [1, 3, 4, 5, 8].length by norm_num)
  have hc4 : A047366.P18253139428526097178.a 4 = 8 := by
    simpa [A047366.P18253139428526097178.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 4 < [1, 3, 4, 5, 8].length by norm_num)
  have hc5 : A047366.P18253139428526097178.a 5 = 10 := by
    have h := hc_rec 5 (by norm_num)
    norm_num [hc0, hc1, hc4] at h
    exact h
  have hc6 : A047366.P18253139428526097178.a 6 = 11 := by
    have h := hc_rec 6 (by norm_num)
    norm_num [hc1, hc2, hc5] at h
    exact h
  have hc7 : A047366.P18253139428526097178.a 7 = 12 := by
    have h := hc_rec 7 (by norm_num)
    norm_num [hc2, hc3, hc6] at h
    exact h
  have hb_form : ∀ k : ℕ,
      A047277.P1341365108916588062.a (3 * k) = 7 * (k : ℤ) ∧
      A047277.P1341365108916588062.a (3 * k + 1) = 7 * (k : ℤ) + 2 ∧
      A047277.P1341365108916588062.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨?_, ?_, ?_⟩ <;> norm_num [hb0, hb1, hb2]
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨?_, ?_, ?_⟩ <;> norm_num [hb3, hb4, hb5]
      have hk2 : 2 ≤ k := by omega
      have ih1 := ih (k - 1) (by omega)
      have ih2 := ih (k - 2) (by omega)
      have hcast1 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        norm_num
      have hcast2 : (((k - 2 : ℕ) : ℤ)) = (k : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]
        norm_num
      have h1 : A047277.P1341365108916588062.a (3 * k) = 7 * (k : ℤ) := by
        have hrec := hb_rec (3 * k) (by omega)
        rw [show 3 * k - 1 = 3 * (k - 1) + 2 by omega,
          show 3 * k - 3 = 3 * (k - 1) by omega,
          show 3 * k - 4 = 3 * (k - 2) + 2 by omega,
          ih1.2.2, ih1.1, ih2.2.2] at hrec
        rw [hrec, hcast1, hcast2]
        ring
      have h2 : A047277.P1341365108916588062.a (3 * k + 1) = 7 * (k : ℤ) + 2 := by
        have hrec := hb_rec (3 * k + 1) (by omega)
        rw [show 3 * k + 1 - 1 = 3 * k by omega,
          show 3 * k + 1 - 3 = 3 * (k - 1) + 1 by omega,
          show 3 * k + 1 - 4 = 3 * (k - 1) by omega,
          h1, ih1.2.1, ih1.1] at hrec
        rw [hrec, hcast1]
        ring
      have h3 : A047277.P1341365108916588062.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
        have hrec := hb_rec (3 * k + 2) (by omega)
        rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega,
          show 3 * k + 2 - 3 = 3 * (k - 1) + 2 by omega,
          show 3 * k + 2 - 4 = 3 * (k - 1) + 1 by omega,
          h2, ih1.2.2, ih1.2.1] at hrec
        rw [hrec, hcast1]
        ring
      exact ⟨h1, h2, h3⟩
  have hc_form : ∀ k : ℕ,
      A047366.P18253139428526097178.a (4 * k) = 7 * (k : ℤ) + 1 ∧
      A047366.P18253139428526097178.a (4 * k + 1) = 7 * (k : ℤ) + 3 ∧
      A047366.P18253139428526097178.a (4 * k + 2) = 7 * (k : ℤ) + 4 ∧
      A047366.P18253139428526097178.a (4 * k + 3) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hc0, hc1, hc2, hc3]
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hc4, hc5, hc6, hc7]
      have hk2 : 2 ≤ k := by omega
      have ih1 := ih (k - 1) (by omega)
      have ih2 := ih (k - 2) (by omega)
      have hcast1 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        norm_num
      have hcast2 : (((k - 2 : ℕ) : ℤ)) = (k : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]
        norm_num
      have h1 : A047366.P18253139428526097178.a (4 * k) = 7 * (k : ℤ) + 1 := by
        have hrec := hc_rec (4 * k) (by omega)
        rw [show 4 * k - 1 = 4 * (k - 1) + 3 by omega,
          show 4 * k - 4 = 4 * (k - 1) by omega,
          show 4 * k - 5 = 4 * (k - 2) + 3 by omega,
          ih1.2.2.2, ih1.1, ih2.2.2.2] at hrec
        rw [hrec, hcast1, hcast2]
        ring
      have h2 : A047366.P18253139428526097178.a (4 * k + 1) = 7 * (k : ℤ) + 3 := by
        have hrec := hc_rec (4 * k + 1) (by omega)
        rw [show 4 * k + 1 - 1 = 4 * k by omega,
          show 4 * k + 1 - 4 = 4 * (k - 1) + 1 by omega,
          show 4 * k + 1 - 5 = 4 * (k - 1) by omega,
          h1, ih1.2.1, ih1.1] at hrec
        rw [hrec, hcast1]
        ring
      have h3 : A047366.P18253139428526097178.a (4 * k + 2) = 7 * (k : ℤ) + 4 := by
        have hrec := hc_rec (4 * k + 2) (by omega)
        rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega,
          show 4 * k + 2 - 4 = 4 * (k - 1) + 2 by omega,
          show 4 * k + 2 - 5 = 4 * (k - 1) + 1 by omega,
          h2, ih1.2.2.1, ih1.2.1] at hrec
        rw [hrec, hcast1]
        ring
      have h4 : A047366.P18253139428526097178.a (4 * k + 3) = 7 * (k : ℤ) + 5 := by
        have hrec := hc_rec (4 * k + 3) (by omega)
        rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega,
          show 4 * k + 3 - 4 = 4 * (k - 1) + 3 by omega,
          show 4 * k + 3 - 5 = 4 * (k - 1) + 2 by omega,
          h3, ih1.2.2.2, ih1.2.2.1] at hrec
        rw [hrec, hcast1]
        ring
      exact ⟨h1, h2, h3, h4⟩
  have hf1B : ∀ j, P6198932380314789868.f1 j =
      A047277.P1341365108916588062.a j := by
    intro j
    simp [P6198932380314789868.f1, A047277]
  have hp_iff : ∀ x : ℕ, (∀ j, P6198932380314789868.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 := by
    intro x
    constructor
    · intro hpx
      have hmod7 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have h := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hmod7 with h | h | h | h | h | h | h
      · exfalso
        have heq : A047277.P1341365108916588062.a (3 * (x / 7)) = (x : ℤ) := by
          rw [(hb_form (x / 7)).1]
          have hx : x = 7 * (x / 7) := by omega
          exact_mod_cast hx.symm
        exact hpx _ (by rw [hf1B]; exact heq)
      · simp [h]
      · exfalso
        have heq : A047277.P1341365108916588062.a (3 * (x / 7) + 1) = (x : ℤ) := by
          rw [(hb_form (x / 7)).2.1]
          have hx : x = 7 * (x / 7) + 2 := by omega
          exact_mod_cast hx.symm
        exact hpx _ (by rw [hf1B]; exact heq)
      · simp [h]
      · simp [h]
      · simp [h]
      · exfalso
        have heq : A047277.P1341365108916588062.a (3 * (x / 7) + 2) = (x : ℤ) := by
          rw [(hb_form (x / 7)).2.2]
          have hx : x = 7 * (x / 7) + 6 := by omega
          exact_mod_cast hx.symm
        exact hpx _ (by rw [hf1B]; exact heq)
    · intro hmod j
      rw [hf1B]
      intro heq
      have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
        have h := Nat.mod_lt j (show 0 < 3 by norm_num)
        omega
      rcases hr with hr | hr | hr
      · have hbval : A047277.P1341365108916588062.a j =
            7 * (((j / 3 : ℕ)) : ℤ) := by
          have hj : j = 3 * (j / 3) := by omega
          conv_lhs => rw [hj]
          exact (hb_form _).1
        rw [hbval] at heq
        rcases hmod with hx | hx | hx | hx <;> omega
      · have hbval : A047277.P1341365108916588062.a j =
            7 * (((j / 3 : ℕ)) : ℤ) + 2 := by
          have hj : j = 3 * (j / 3) + 1 := by omega
          conv_lhs => rw [hj]
          exact (hb_form _).2.1
        rw [hbval] at heq
        rcases hmod with hx | hx | hx | hx <;> omega
      · have hbval : A047277.P1341365108916588062.a j =
            7 * (((j / 3 : ℕ)) : ℤ) + 6 := by
          have hj : j = 3 * (j / 3) + 2 := by omega
          conv_lhs => rw [hj]
          exact (hb_form _).2.2
        rw [hbval] at heq
        rcases hmod with hx | hx | hx | hx <;> omega
  have hinf : ({x : ℕ | ∀ j, P6198932380314789868.f1 j ≠ (x : ℤ)} : Set ℕ).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1) + 1, ?_, by omega⟩
    show ∀ j, P6198932380314789868.f1 j ≠ ((7 * (a + 1) + 1 : ℕ) : ℤ)
    exact (hp_iff _).mpr (Or.inl (by omega))
  have hcount_form : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P6198932380314789868.f1 j ≠ (x : ℤ)) m =
        4 * (m / 7) + ((if 2 ≤ m % 7 then 1 else 0) +
          (if 4 ≤ m % 7 then 1 else 0) +
          (if 5 ≤ m % 7 then 1 else 0) +
          (if 6 ≤ m % 7 then 1 else 0)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have ih' := ih m' (by omega)
        rw [Nat.count_succ, ih']
        have hr : m' % 7 = 0 ∨ m' % 7 = 1 ∨ m' % 7 = 2 ∨ m' % 7 = 3 ∨
            m' % 7 = 4 ∨ m' % 7 = 5 ∨ m' % 7 = 6 := by
          have h := Nat.mod_lt m' (show 0 < 7 by norm_num)
          omega
        rcases hr with hr | hr | hr | hr | hr | hr | hr
        · have hpm : ¬ ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 := by omega
          have hm : (m' + 1) % 7 = 1 := by omega
          simp [hpm, hr, hd, hm] <;> omega
        · have hpm : ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 := by omega
          have hm : (m' + 1) % 7 = 2 := by omega
          simp [hpm, hr, hd, hm] <;> omega
        · have hpm : ¬ ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 := by omega
          have hm : (m' + 1) % 7 = 3 := by omega
          simp [hpm, hr, hd, hm] <;> omega
        · have hpm : ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 := by omega
          have hm : (m' + 1) % 7 = 4 := by omega
          simp [hpm, hr, hd, hm] <;> omega
        · have hpm : ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 := by omega
          have hm : (m' + 1) % 7 = 5 := by omega
          simp [hpm, hr, hd, hm] <;> omega
        · have hpm : ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 := by omega
          have hm : (m' + 1) % 7 = 6 := by omega
          simp [hpm, hr, hd, hm] <;> omega
        · have hpm : ¬ ∀ j, P6198932380314789868.f1 j ≠ (m' : ℤ) := by
            rw [hp_iff]
            simp [hr]
          have hd : (m' + 1) / 7 = m' / 7 + 1 := by omega
          have hm : (m' + 1) % 7 = 0 := by omega
          simp [hpm, hr, hd, hm] <;> omega
  have hC_nat : ∀ n : ℕ, ∃ x : ℕ,
      (x : ℤ) = A047366.P18253139428526097178.a n ∧
      Nat.count (fun x : ℕ => ∀ j, P6198932380314789868.f1 j ≠ (x : ℤ)) x = n ∧
      ∀ j, P6198932380314789868.f1 j ≠ (x : ℤ) := by
    intro n
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have h := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨7 * (n / 4) + 1, ?_, ?_, ?_⟩
      · have hCval : A047366.P18253139428526097178.a n =
            7 * (((n / 4 : ℕ)) : ℤ) + 1 := by
          have hnn : n = 4 * (n / 4) + 0 := by omega
          conv_lhs => rw [hnn]
          simpa using (hc_form (n / 4)).1
        rw [hCval]
        push_cast
        ring
      · rw [hcount_form]
        have hd : (7 * (n / 4) + 1) / 7 = n / 4 := by omega
        have hm : (7 * (n / 4) + 1) % 7 = 1 := by omega
        rw [hd, hm]
        norm_num <;> omega
      · exact (hp_iff _).mpr (Or.inl (by omega))
    · refine ⟨7 * (n / 4) + 3, ?_, ?_, ?_⟩
      · have hCval : A047366.P18253139428526097178.a n =
            7 * (((n / 4 : ℕ)) : ℤ) + 3 := by
          have hnn : n = 4 * (n / 4) + 1 := by omega
          conv_lhs => rw [hnn]
          exact (hc_form (n / 4)).2.1
        rw [hCval]
        push_cast
        ring
      · rw [hcount_form]
        have hd : (7 * (n / 4) + 3) / 7 = n / 4 := by omega
        have hm : (7 * (n / 4) + 3) % 7 = 3 := by omega
        rw [hd, hm]
        norm_num <;> omega
      · exact (hp_iff _).mpr (Or.inr (Or.inl (by omega)))
    · refine ⟨7 * (n / 4) + 4, ?_, ?_, ?_⟩
      · have hCval : A047366.P18253139428526097178.a n =
            7 * (((n / 4 : ℕ)) : ℤ) + 4 := by
          have hnn : n = 4 * (n / 4) + 2 := by omega
          conv_lhs => rw [hnn]
          exact (hc_form (n / 4)).2.2.1
        rw [hCval]
        push_cast
        ring
      · rw [hcount_form]
        have hd : (7 * (n / 4) + 4) / 7 = n / 4 := by omega
        have hm : (7 * (n / 4) + 4) % 7 = 4 := by omega
        rw [hd, hm]
        norm_num <;> omega
      · exact (hp_iff _).mpr (Or.inr (Or.inr (Or.inl (by omega))))
    · refine ⟨7 * (n / 4) + 5, ?_, ?_, ?_⟩
      · have hCval : A047366.P18253139428526097178.a n =
            7 * (((n / 4 : ℕ)) : ℤ) + 5 := by
          have hnn : n = 4 * (n / 4) + 3 := by omega
          conv_lhs => rw [hnn]
          exact (hc_form (n / 4)).2.2.2
        rw [hCval]
        push_cast
        ring
      · rw [hcount_form]
        have hd : (7 * (n / 4) + 5) / 7 = n / 4 := by omega
        have hm : (7 * (n / 4) + 5) % 7 = 5 := by omega
        rw [hd, hm]
        norm_num <;> omega
      · exact (hp_iff _).mpr (Or.inr (Or.inr (Or.inr (by omega))))
  intro n
  obtain ⟨x, hxcast, hxcount, hpx⟩ := hC_nat n
  have hnth : SequenceMachineLib.nth
      (fun x : ℕ => ∀ j, P6198932380314789868.f1 j ≠ (x : ℤ)) n = x := by
    rw [SequenceMachineLib.nth_eq, ← hxcount]
    exact Nat.nth_count hpx
  simp only [P6198932380314789868.a, SequenceMachineLib.memo_apply]
  rw [hnth]
  have hn1 : n + 1 - 1 = n := by omega
  simp only [A047366, hn1]
  exact hxcast
