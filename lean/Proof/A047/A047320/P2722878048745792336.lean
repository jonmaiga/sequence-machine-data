import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047382(n+1), A017053(n)]` -/
theorem A047320.P2722878048745792336.correct : A047320.P2722878048745792336.Spec := by
  classical
  set p : ℕ → Prop := fun x : ℕ => (∃ j, P2722878048745792336.f1 j = (x : ℤ)) ∨ ∃ j, P2722878048745792336.f2 j = (x : ℤ) with hpdef
  have hB0 : A047382.P7666088455482329540.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (n := 0) (by simp)
    simpa [A047382.P7666088455482329540.a] using h
  have hBrec : ∀ n, 1 ≤ n → A047382.P7666088455482329540.a n = 7 * ((n : ℤ) + 1) - A047382.P7666088455482329540.a (n - 1) - 9 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [A047382.P7666088455482329540.a, hlt] using h
  have hB : ∀ m, A047382.P7666088455482329540.a (2 * m) = 7 * (m : ℤ) ∧ A047382.P7666088455482329540.a (2 * m + 1) = 7 * (m : ℤ) + 5 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using hB0
      · simpa [hB0] using hBrec 1 (by norm_num)
    | succ m ih =>
      have hfirst : A047382.P7666088455482329540.a (2 * (m + 1)) = 7 * ((m + 1 : ℕ) : ℤ) := by
        have h := hBrec (2 * (m + 1)) (by omega)
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, ih.2] at h
        rw [h]; push_cast; ring
      have hsecond : A047382.P7666088455482329540.a (2 * (m + 1) + 1) = 7 * ((m + 1 : ℕ) : ℤ) + 5 := by
        have h := hBrec (2 * (m + 1) + 1) (by omega)
        rw [show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega, hfirst] at h
        rw [h]; push_cast; ring
      exact ⟨hfirst, hsecond⟩
  have hA0 : A047320.P2280778315708017815.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hA1 : A047320.P2280778315708017815.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hA2 : A047320.P2280778315708017815.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hA3 : A047320.P2280778315708017815.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hArec : ∀ n, 4 ≤ n → A047320.P2280778315708017815.a n = A047320.P2280778315708017815.a (n - 1) + A047320.P2280778315708017815.a (n - 3) - A047320.P2280778315708017815.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047320.P2280778315708017815.a, h1, h3, h4] using h
  have hA : ∀ m, A047320.P2280778315708017815.a (3 * m) = 7 * (m : ℤ) ∧ A047320.P2280778315708017815.a (3 * m + 1) = 7 * (m : ℤ) + 5 ∧ A047320.P2280778315708017815.a (3 * m + 2) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨?_, ?_, ?_⟩
        · simpa using hA0
        · simpa using hA1
        · simpa using hA2
      · by_cases hm1 : m = 1
        · subst hm1
          have h4v : A047320.P2280778315708017815.a 4 = 12 := by
            have h := hArec 4 (by norm_num)
            norm_num [hA0, hA1, hA3] at h
            exact h
          have h5v : A047320.P2280778315708017815.a 5 = 13 := by
            have h := hArec 5 (by norm_num)
            norm_num [hA1, hA2, h4v] at h
            exact h
          refine ⟨?_, ?_, ?_⟩
          · simpa using hA3
          · simpa using h4v
          · simpa using h5v
        · have hm2 : 2 ≤ m := by omega
          obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
          have ht1 := ih (t + 1) (by omega)
          have ht0 := ih t (by omega)
          have hfirst : A047320.P2280778315708017815.a (3 * (t + 2)) = 7 * ((t + 2 : ℕ) : ℤ) := by
            have h := hArec (3 * (t + 2)) (by omega)
            rw [show 3 * (t + 2) - 1 = 3 * (t + 1) + 2 by omega, show 3 * (t + 2) - 3 = 3 * (t + 1) by omega, show 3 * (t + 2) - 4 = 3 * t + 2 by omega, ht1.2.2, ht1.1, ht0.2.2] at h
            rw [h]; push_cast; ring
          have hsecond : A047320.P2280778315708017815.a (3 * (t + 2) + 1) = 7 * ((t + 2 : ℕ) : ℤ) + 5 := by
            have h := hArec (3 * (t + 2) + 1) (by omega)
            rw [show 3 * (t + 2) + 1 - 1 = 3 * (t + 2) by omega, show 3 * (t + 2) + 1 - 3 = 3 * (t + 1) + 1 by omega, show 3 * (t + 2) + 1 - 4 = 3 * (t + 1) by omega, hfirst, ht1.2.1, ht1.1] at h
            rw [h]; push_cast; ring
          have hthird : A047320.P2280778315708017815.a (3 * (t + 2) + 2) = 7 * ((t + 2 : ℕ) : ℤ) + 6 := by
            have h := hArec (3 * (t + 2) + 2) (by omega)
            rw [show 3 * (t + 2) + 2 - 1 = 3 * (t + 2) + 1 by omega, show 3 * (t + 2) + 2 - 3 = 3 * (t + 1) + 2 by omega, show 3 * (t + 2) + 2 - 4 = 3 * (t + 1) + 1 by omega, hsecond, ht1.2.2, ht1.2.1] at h
            rw [h]; push_cast; ring
          exact ⟨hfirst, hsecond, hthird⟩
  have hf1 : ∀ j, P2722878048745792336.f1 j = A047382.P7666088455482329540.a j := by
    intro j
    simp [P2722878048745792336.f1, A047382]
  have hf2 : ∀ j, P2722878048745792336.f2 j = 7 * (j : ℤ) + 6 := by
    intro j
    simp [P2722878048745792336.f2, A017053, A017053.P7458143650627556555.a]
  have hp : ∀ x, p x ↔ x % 7 = 0 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hjmod | hjmod
        · have hj2 : j = 2 * (j / 2) := by omega
          rw [hj2, (hB (j / 2)).1] at hj; omega
        · have hj2 : j = 2 * (j / 2) + 1 := by omega
          rw [hj2, (hB (j / 2)).2] at hj; omega
      · rw [hf2 j] at hj; omega
    · intro hx
      simp only [hpdef]
      rcases hx with h | h | h
      · refine Or.inl ⟨2 * (x / 7), ?_⟩
        rw [hf1, (hB (x / 7)).1]
        have hxeq : x = 7 * (x / 7) := by omega
        omega
      · refine Or.inl ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf1, (hB (x / 7)).2]
        have hxeq : x = 7 * (x / 7) + 5 := by omega
        omega
      · refine Or.inr ⟨x / 7, ?_⟩
        rw [hf2]
        have hxeq : x = 7 * (x / 7) + 6 := by omega
        omega
  have hpe : ∀ m, p (7 * m) ∧ ¬ p (7 * m + 1) ∧ ¬ p (7 * m + 2) ∧ ¬ p (7 * m + 3) ∧ ¬ p (7 * m + 4) ∧ p (7 * m + 5) ∧ p (7 * m + 6) := by
    intro m
    simp only [hp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have cstepT : ∀ {x}, p x → Nat.count p (x + 1) = Nat.count p x + 1 := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have cstepF : ∀ {x}, ¬ p x → Nat.count p (x + 1) = Nat.count p x := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have hc0 : Nat.count p 0 = 0 := by simp
  have hc1 : Nat.count p 1 = 1 := by
    have h := cstepT (x := 0) (by simpa using (hpe 0).1)
    simpa [hc0] using h
  have hc2 : Nat.count p 2 = 1 := by
    have h := cstepF (x := 1) (by simpa using (hpe 0).2.1)
    simpa [hc1] using h
  have hc3 : Nat.count p 3 = 1 := by
    have h := cstepF (x := 2) (by simpa using (hpe 0).2.2.1)
    simpa [hc2] using h
  have hc4 : Nat.count p 4 = 1 := by
    have h := cstepF (x := 3) (by simpa using (hpe 0).2.2.2.1)
    simpa [hc3] using h
  have hc5 : Nat.count p 5 = 1 := by
    have h := cstepF (x := 4) (by simpa using (hpe 0).2.2.2.2.1)
    simpa [hc4] using h
  have hc6 : Nat.count p 6 = 2 := by
    have h := cstepT (x := 5) (by simpa using (hpe 0).2.2.2.2.2.1)
    simpa [hc5] using h
  have hcount : ∀ m, Nat.count p (7 * m) = 3 * m ∧ Nat.count p (7 * m + 5) = 3 * m + 1 ∧ Nat.count p (7 * m + 6) = 3 * m + 2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hc0
      · simpa using hc5
      · simpa using hc6
    | succ m ih =>
      have hm0 := hpe m
      have hm1 := hpe (m + 1)
      have hp7 : p (7 * m + 7) := by
        have h := hm1.1
        rwa [show 7 * (m + 1) = 7 * m + 7 by ring] at h
      have hp8 : ¬ p (7 * m + 8) := by
        have h := hm1.2.1
        rwa [show 7 * (m + 1) + 1 = 7 * m + 8 by ring] at h
      have hp9 : ¬ p (7 * m + 9) := by
        have h := hm1.2.2.1
        rwa [show 7 * (m + 1) + 2 = 7 * m + 9 by ring] at h
      have hp10 : ¬ p (7 * m + 10) := by
        have h := hm1.2.2.2.1
        rwa [show 7 * (m + 1) + 3 = 7 * m + 10 by ring] at h
      have hp11 : ¬ p (7 * m + 11) := by
        have h := hm1.2.2.2.2.1
        rwa [show 7 * (m + 1) + 4 = 7 * m + 11 by ring] at h
      have hp12 : p (7 * m + 12) := by
        have h := hm1.2.2.2.2.2.1
        rwa [show 7 * (m + 1) + 5 = 7 * m + 12 by ring] at h
      have hc7 : Nat.count p (7 * m + 7) = 3 * m + 3 := by
        have h := cstepT (x := 7 * m + 6) hm0.2.2.2.2.2.2
        simpa [ih.2.2] using h
      have hc8 : Nat.count p (7 * m + 8) = 3 * m + 4 := by
        have h := cstepT (x := 7 * m + 7) hp7
        simpa [hc7] using h
      have hc9 : Nat.count p (7 * m + 9) = 3 * m + 4 := by
        have h := cstepF (x := 7 * m + 8) hp8
        simpa [hc8] using h
      have hc10 : Nat.count p (7 * m + 10) = 3 * m + 4 := by
        have h := cstepF (x := 7 * m + 9) hp9
        simpa [hc9] using h
      have hc11 : Nat.count p (7 * m + 11) = 3 * m + 4 := by
        have h := cstepF (x := 7 * m + 10) hp10
        simpa [hc10] using h
      have hc12 : Nat.count p (7 * m + 12) = 3 * m + 4 := by
        have h := cstepF (x := 7 * m + 11) hp11
        simpa [hc11] using h
      have hc13 : Nat.count p (7 * m + 13) = 3 * m + 5 := by
        have h := cstepT (x := 7 * m + 12) hp12
        simpa [hc12] using h
      refine ⟨?_, ?_, ?_⟩
      · rw [show 7 * (m + 1) = 7 * m + 7 by ring, hc7]; ring
      · rw [show 7 * (m + 1) + 5 = 7 * m + 12 by ring, hc12]; ring
      · rw [show 7 * (m + 1) + 6 = 7 * m + 13 by ring, hc13]; ring
  have hnth : ∀ m, Nat.nth p (3 * m) = 7 * m ∧ Nat.nth p (3 * m + 1) = 7 * m + 5 ∧ Nat.nth p (3 * m + 2) = 7 * m + 6 := by
    intro m
    have hpm := hpe m
    refine ⟨?_, ?_, ?_⟩
    · have h := Nat.nth_count hpm.1
      rw [(hcount m).1] at h; exact h
    · have h := Nat.nth_count hpm.2.2.2.2.2.1
      rw [(hcount m).2.1] at h; exact h
    · have h := Nat.nth_count hpm.2.2.2.2.2.2
      rw [(hcount m).2.2] at h; exact h
  have ha : ∀ k, P2722878048745792336.a k = Nat.nth p k := by
    intro k
    simp only [P2722878048745792336.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hpdef]
  intro n
  have hR : A047320 (n + 1) = A047320.P2280778315708017815.a n := by
    simp [A047320]
  rw [ha n, hR]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr
  · have hn_eq : n = 3 * (n / 3) := by omega
    rw [hn_eq, (hnth (n / 3)).1, (hA (n / 3)).1]
    omega
  · have hn_eq : n = 3 * (n / 3) + 1 := by omega
    rw [hn_eq, (hnth (n / 3)).2.1, (hA (n / 3)).2.1]
    omega
  · have hn_eq : n = 3 * (n / 3) + 2 := by omega
    rw [hn_eq, (hnth (n / 3)).2.2, (hA (n / 3)).2.2]
    omega
