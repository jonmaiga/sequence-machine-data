import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[2*n+1-xor(3, n+2)]+n-1` -/
theorem A047397.P6582212716711365257.correct : A047397.P6582212716711365257.Spec := by
  intro n
  have hs0 : P16389520956584538391.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hs1 : P16389520956584538391.a 1 = 1 := by
    show SequenceMachineLib.rec ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hs2 : P16389520956584538391.a 2 = 2 := by
    show SequenceMachineLib.rec ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 2
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hs3 : P16389520956584538391.a 3 = 6 := by
    show SequenceMachineLib.rec ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hs4 : P16389520956584538391.a 4 = 8 := by
    show SequenceMachineLib.rec ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 8
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hstep : ∀ m : ℕ, 5 ≤ m →
      P16389520956584538391.a m =
        P16389520956584538391.a (m - 1) + P16389520956584538391.a (m - 4) -
          P16389520956584538391.a (m - 5) := by
    intro m hm
    show SequenceMachineLib.rec ([0, 1, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m =
      P16389520956584538391.a (m - 1) + P16389520956584538391.a (m - 4) -
        P16389520956584538391.a (m - 5)
    rw [SequenceMachineLib.rec_of_le _ _ hm]
    simp [show m - 1 < m by omega, show m - 4 < m by omega,
      show m - 5 < m by omega, P16389520956584538391.a]
  have hB : ∀ m : ℕ, P16389520956584538391.a m =
      if m % 4 = 0 then 2 * (m : ℤ)
      else if m % 4 = 1 then 2 * (m : ℤ) - 1
      else if m % 4 = 2 then 2 * (m : ℤ) - 2 else 2 * (m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> simp [hs0, hs1, hs2, hs3, hs4]
      · have hm5 : 5 ≤ m := by omega
        rw [hstep m hm5, ih (m - 1) (by omega), ih (m - 4) (by omega),
          ih (m - 5) (by omega)]
        have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hmod with hr | hr | hr | hr
        · have h1 : (m - 1) % 4 = 3 := by omega
          have h4 : (m - 4) % 4 = 0 := by omega
          have h5 : (m - 5) % 4 = 3 := by omega
          simp [hr, h1, h4, h5] <;> omega
        · have h1 : (m - 1) % 4 = 0 := by omega
          have h4 : (m - 4) % 4 = 1 := by omega
          have h5 : (m - 5) % 4 = 0 := by omega
          simp [hr, h1, h4, h5] <;> omega
        · have h1 : (m - 1) % 4 = 1 := by omega
          have h4 : (m - 4) % 4 = 2 := by omega
          have h5 : (m - 5) % 4 = 1 := by omega
          simp [hr, h1, h4, h5] <;> omega
        · have h1 : (m - 1) % 4 = 2 := by omega
          have h4 : (m - 4) % 4 = 3 := by omega
          have h5 : (m - 5) % 4 = 2 := by omega
          simp [hr, h1, h4, h5] <;> omega
  have hx4 : ∀ t r : ℕ, r < 4 → Nat.xor 3 (4 * t + r) = 4 * t + Nat.xor 3 r := by
    intro t r hr
    have hr' : Nat.xor 3 r < 4 := by
      interval_cases r <;> decide
    have hb0 : ∀ a : ℕ, (4 * t + a).testBit 0 = a.testBit 0 := by
      intro a
      have hmod : (4 * t + a) % 2 = a % 2 := by omega
      simp [hmod]
    have hb1 : ∀ a : ℕ, a < 4 →
        (4 * t + a).testBit (Nat.succ Nat.zero) = a.testBit (Nat.succ Nat.zero) := by
      intro a ha
      have hd : (4 * t + a) / 2 = 2 * t + a / 2 := by omega
      have hmod : (2 * t + a / 2) % 2 = (a / 2) % 2 := by omega
      simp [Nat.testBit_succ, hd, hmod]
    have hb2 : ∀ a : ℕ, a < 4 → ∀ s : ℕ,
        (4 * t + a).testBit (Nat.succ (Nat.succ s)) = t.testBit s := by
      intro a ha s
      have hd1 : (4 * t + a) / 2 = 2 * t + a / 2 := by omega
      have hd2 : (2 * t + a / 2) / 2 = t := by omega
      simp [Nat.testBit_succ, hd1, hd2]
    apply Nat.eq_of_testBit_eq
    intro i
    have e1 : Nat.xor 3 (4 * t + r) = (3 : ℕ) ^^^ (4 * t + r) := rfl
    have e2 : Nat.xor 3 r = (3 : ℕ) ^^^ r := rfl
    rw [e1, e2, Nat.testBit_xor]
    cases i with
    | zero =>
        simp [hb0, Nat.testBit_xor]
        by_cases hpar : r % 2 = 1
        · have h2 : (3 + r) % 2 = 0 := by omega
          simp [hpar, h2]
        · have h2 : (3 + r) % 2 = 1 := by omega
          simp [hpar, h2]
    | succ i =>
        cases i with
        | zero =>
            simp [hb1 r hr, hb1 ((3 : ℕ) ^^^ r) hr', Nat.testBit_xor]
        | succ s =>
            have h3 : (3 : ℕ).testBit (Nat.succ (Nat.succ s)) = false := by
              simp [Nat.testBit_succ]
            simp [hb2 r hr s, hb2 ((3 : ℕ) ^^^ r) hr' s, h3]
  have hf0 : ∀ t : ℕ, P6582212716711365257.f1 (4 * t) = 4 * (t : ℤ) := by
    intro t
    have hx : Nat.xor 3 (4 * t + 2) = 4 * t + 1 := by
      rw [hx4 t 2 (by norm_num), show Nat.xor 3 2 = 1 by decide]
    show (2 * (4 * t) + 1 : ℤ) - (Nat.xor 3 (4 * t + 2) : ℤ) = 4 * (t : ℤ)
    rw [hx]
    push_cast
    ring
  have hf1 : ∀ t : ℕ, P6582212716711365257.f1 (4 * t + 1) = 4 * (t : ℤ) + 3 := by
    intro t
    have hx : Nat.xor 3 (4 * t + 1 + 2) = 4 * t := by
      have h := hx4 t 3 (by norm_num)
      rw [show Nat.xor 3 3 = 0 by decide] at h
      simp only [add_zero] at h
      rw [show 4 * t + 1 + 2 = 4 * t + 3 by ring]
      exact h
    show (2 * (4 * t + 1) + 1 : ℤ) - (Nat.xor 3 (4 * t + 1 + 2) : ℤ) = 4 * (t : ℤ) + 3
    rw [hx]
    push_cast
    ring
  have hf2 : ∀ t : ℕ, P6582212716711365257.f1 (4 * t + 2) = 4 * (t : ℤ) - 2 := by
    intro t
    have hx : Nat.xor 3 (4 * t + 2 + 2) = 4 * t + 7 := by
      rw [show 4 * t + 2 + 2 = 4 * (t + 1) + 0 by ring,
        hx4 (t + 1) 0 (by norm_num), show Nat.xor 3 0 = 3 by decide]
      ring
    show (2 * (4 * t + 2) + 1 : ℤ) - (Nat.xor 3 (4 * t + 2 + 2) : ℤ) = 4 * (t : ℤ) - 2
    rw [hx]
    push_cast
    ring
  have hf3 : ∀ t : ℕ, P6582212716711365257.f1 (4 * t + 3) = 4 * (t : ℤ) + 1 := by
    intro t
    have hx : Nat.xor 3 (4 * t + 3 + 2) = 4 * t + 6 := by
      rw [show 4 * t + 3 + 2 = 4 * (t + 1) + 1 by ring,
        hx4 (t + 1) 1 (by norm_num), show Nat.xor 3 1 = 2 by decide]
      ring
    show (2 * (4 * t + 3) + 1 : ℤ) - (Nat.xor 3 (4 * t + 3 + 2) : ℤ) = 4 * (t : ℤ) + 1
    rw [hx]
    push_cast
    ring
  have hf_le : ∀ j : ℕ, P6582212716711365257.f1 j ≤ (j : ℤ) + 2 ∧
      (j % 4 = 1 ∨ P6582212716711365257.f1 j ≤ (j : ℤ)) := by
    intro j
    obtain ⟨t, ht | ht | ht | ht⟩ :
        ∃ t : ℕ, j = 4 * t ∨ j = 4 * t + 1 ∨ j = 4 * t + 2 ∨ j = 4 * t + 3 :=
      ⟨j / 4, by omega⟩
    · subst ht
      rw [hf0 t]
      refine ⟨by push_cast; omega, Or.inr (by push_cast; omega)⟩
    · subst ht
      rw [hf1 t]
      refine ⟨by push_cast; omega, Or.inl (by omega)⟩
    · subst ht
      rw [hf2 t]
      refine ⟨by push_cast; omega, Or.inr (by push_cast; omega)⟩
    · subst ht
      rw [hf3 t]
      refine ⟨by push_cast; omega, Or.inr (by push_cast; omega)⟩
  have finish : ∀ m : ℕ,
      (n : ℤ) < P6582212716711365257.f1 m →
      (∀ j : ℕ, j < m → ¬ (n : ℤ) < P6582212716711365257.f1 j) →
      (m : ℤ) + ((n : ℤ) - 1) = P16389520956584538391.a n →
      P6582212716711365257.a n = A047397 (n + 1) := by
    intro m hm_pos hm_le hm_val
    have hcount : Nat.count (fun j : ℕ => (n : ℤ) < P6582212716711365257.f1 j) m = 0 := by
      rw [Nat.count_eq_card_filter_range]
      have hempty : Finset.filter (fun j : ℕ => (n : ℤ) < P6582212716711365257.f1 j)
          (Finset.range m) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false, not_and]
        intro hj
        exact hm_le j hj
      rw [hempty]
      simp
    have hnth : Nat.nth (fun j : ℕ => (n : ℤ) < P6582212716711365257.f1 j) 0 = m := by
      have h := Nat.nth_count (p := fun j : ℕ => (n : ℤ) < P6582212716711365257.f1 j) hm_pos
      rw [hcount] at h
      exact h
    show (SequenceMachineLib.nth (fun j : ℕ => (n : ℤ) < P6582212716711365257.f1 j) 0 : ℤ) +
        ((n : ℤ) - 1) = P16389520956584538391.a n
    rw [SequenceMachineLib.nth_eq, hnth]
    exact hm_val
  have hnmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hnmod with hr | hr | hr | hr
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k := ⟨n / 4, by omega⟩
    have hn_cast : (n : ℤ) = 4 * (k : ℤ) := by
      rw [hk]
      push_cast
      ring
    have hm_pos : (n : ℤ) < P6582212716711365257.f1 (4 * k + 1) := by
      rw [hf1 k]
      omega
    have hm_le : ∀ j : ℕ, j < 4 * k + 1 →
        ¬ (n : ℤ) < P6582212716711365257.f1 j := by
      intro j hj hpred
      obtain ⟨h1, h2⟩ := hf_le j
      rcases h2 with hmod | hmod <;> omega
    have hv : ((4 * k + 1 : ℕ) : ℤ) + ((n : ℤ) - 1) = P16389520956584538391.a n := by
      rw [hB n]
      split_ifs <;> push_cast <;> omega
    exact finish _ hm_pos hm_le hv
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    have hn_cast : (n : ℤ) = 4 * (k : ℤ) + 1 := by
      rw [hk]
      push_cast
      ring
    have hm_pos : (n : ℤ) < P6582212716711365257.f1 (4 * k + 1) := by
      rw [hf1 k]
      omega
    have hm_le : ∀ j : ℕ, j < 4 * k + 1 →
        ¬ (n : ℤ) < P6582212716711365257.f1 j := by
      intro j hj hpred
      obtain ⟨h1, h2⟩ := hf_le j
      rcases h2 with hmod | hmod <;> omega
    have hv : ((4 * k + 1 : ℕ) : ℤ) + ((n : ℤ) - 1) = P16389520956584538391.a n := by
      rw [hB n]
      split_ifs <;> push_cast <;> omega
    exact finish _ hm_pos hm_le hv
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    have hn_cast : (n : ℤ) = 4 * (k : ℤ) + 2 := by
      rw [hk]
      push_cast
      ring
    have hm_pos : (n : ℤ) < P6582212716711365257.f1 (4 * k + 1) := by
      rw [hf1 k]
      omega
    have hm_le : ∀ j : ℕ, j < 4 * k + 1 →
        ¬ (n : ℤ) < P6582212716711365257.f1 j := by
      intro j hj hpred
      obtain ⟨h1, h2⟩ := hf_le j
      rcases h2 with hmod | hmod <;> omega
    have hv : ((4 * k + 1 : ℕ) : ℤ) + ((n : ℤ) - 1) = P16389520956584538391.a n := by
      rw [hB n]
      split_ifs <;> push_cast <;> omega
    exact finish _ hm_pos hm_le hv
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have hn_cast : (n : ℤ) = 4 * (k : ℤ) + 3 := by
      rw [hk]
      push_cast
      ring
    have hm_pos : (n : ℤ) < P6582212716711365257.f1 (4 * k + 4) := by
      rw [show 4 * k + 4 = 4 * (k + 1) by ring, hf0 (k + 1)]
      push_cast
      omega
    have hm_le : ∀ j : ℕ, j < 4 * k + 4 →
        ¬ (n : ℤ) < P6582212716711365257.f1 j := by
      intro j hj hpred
      obtain ⟨h1, h2⟩ := hf_le j
      rcases h2 with hmod | hmod <;> omega
    have hv : ((4 * k + 4 : ℕ) : ℤ) + ((n : ℤ) - 1) = P16389520956584538391.a n := by
      rw [hB n]
      split_ifs <;> push_cast <;> omega
    exact finish _ hm_pos hm_le hv
