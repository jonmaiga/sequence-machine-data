import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+1, 6), (2*n)%3]` -/
theorem A047236.P562262638443292040.correct : A047236.P562262638443292040.Spec := by
  set p : ℕ → Prop := fun j => P562262638443292040.f1 j < P562262638443292040.f2 j with hpdef
  have hv : ∀ l : ℕ, 0 < l → (SequenceMachineLib.valuation l 6 = 0 ↔ ¬ 6 ∣ l) := by
    intro l hl
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _ hdvd
        exact h ⟨by norm_num, hl, hdvd⟩
      · intro _
        rfl
  have hp_iff : ∀ j, p j ↔ (j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 4) := by
    intro j
    have hvj := hv (j + 1) (by omega)
    have hmod : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by
      have hlt := Nat.mod_lt j (show 0 < 6 by norm_num)
      omega
    have hpj : p j ↔ SequenceMachineLib.valuation (j + 1) 6 < (2 * j) % 3 := by
      simp only [hpdef, P562262638443292040.f1, P562262638443292040.f2, SequenceMachineLib.memo_apply]
    rw [hpj]
    rcases hmod with h | h | h | h | h | h
    · have h3 : (2 * j) % 3 = 0 := by omega
      rw [h3]
      simp [h]
    · have h3 : (2 * j) % 3 = 2 := by omega
      have hv0 : SequenceMachineLib.valuation (j + 1) 6 = 0 := hvj.mpr (by omega)
      rw [h3, hv0]
      simp [h]
    · have h3 : (2 * j) % 3 = 1 := by omega
      have hv0 : SequenceMachineLib.valuation (j + 1) 6 = 0 := hvj.mpr (by omega)
      rw [h3, hv0]
      simp [h]
    · have h3 : (2 * j) % 3 = 0 := by omega
      rw [h3]
      simp [h]
    · have h3 : (2 * j) % 3 = 2 := by omega
      have hv0 : SequenceMachineLib.valuation (j + 1) 6 = 0 := hvj.mpr (by omega)
      rw [h3, hv0]
      simp [h]
    · have h3 : (2 * j) % 3 = 1 := by omega
      have hvpos : 0 < SequenceMachineLib.valuation (j + 1) 6 := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact (hvj.mp hz) (by omega)
      rw [h3]
      constructor
      · intro hh
        exfalso
        omega
      · intro hh
        rcases hh with hh | hh | hh <;> omega
  set g : ℕ → ℕ := fun n => 2 * n + (if n % 3 = 0 then 1 else 0) with hgdef
  have hg : ∀ n, g n = 2 * n + (if n % 3 = 0 then 1 else 0) := by
    intro n
    simp only [hgdef]
  have hcount_succ : ∀ m, Nat.count p (m + 1) = Nat.count p m + (if p m then 1 else 0) := by
    intro m
    first
      | rfl
      | exact Nat.count_succ (p := p) m
      | simp [Nat.count, Finset.range_succ]
  have hcount_zero : Nat.count p 0 = 0 := by
    first
      | rfl
      | exact Nat.count_zero
      | simp [Nat.count]
  have hkey : ∀ n, p (g n) ∧ Nat.count p (g n) = n := by
    intro n
    induction n with
    | zero =>
      have hg0 : g 0 = 1 := by simp [hg]
      rw [hg0]
      constructor
      · exact (hp_iff 1).mpr (Or.inl rfl)
      · have hp0 : ¬ p 0 := by
          intro hh
          have hh2 := (hp_iff 0).mp hh
          simp at hh2
        rw [show Nat.count p 1 = Nat.count p (0 + 1) from rfl, hcount_succ, if_neg hp0, hcount_zero]
    | succ n ih =>
      obtain ⟨ihp, ihc⟩ := ih
      show p (g (n + 1)) ∧ Nat.count p (g (n + 1)) = n + 1
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
        omega
      rcases hcases with hn | hn | hn
      · have hgn : g n = 2 * n + 1 := by
          rw [hg n, if_pos hn]
        have hgs : g (n + 1) = 2 * n + 2 := by
          rw [hg (n + 1), if_neg (by omega)]
          omega
        constructor
        · rw [hgs]
          exact (hp_iff _).mpr (Or.inr (Or.inl (by omega)))
        · have hp1 : p (2 * n + 1) := (hp_iff _).mpr (Or.inl (by omega))
          rw [hgs, show 2 * n + 2 = (2 * n + 1) + 1 by omega, hcount_succ, if_pos hp1, ← hgn, ihc]
      · have hgn : g n = 2 * n := by
          rw [hg n, if_neg (by omega)]
          omega
        have hgs : g (n + 1) = 2 * n + 2 := by
          rw [hg (n + 1), if_neg (by omega)]
          omega
        have hp2n : p (2 * n) := (hp_iff _).mpr (Or.inr (Or.inl (by omega)))
        have hnp1 : ¬ p (2 * n + 1) := by
          intro hh
          have hh2 := (hp_iff _).mp hh
          omega
        constructor
        · rw [hgs]
          exact (hp_iff _).mpr (Or.inr (Or.inr (by omega)))
        · rw [hgs, show 2 * n + 2 = (2 * n + 1) + 1 by omega, hcount_succ, if_neg hnp1, hcount_succ, if_pos hp2n, ← hgn, ihc]
      · have hgn : g n = 2 * n := by
          rw [hg n, if_neg (by omega)]
          omega
        have hgs : g (n + 1) = 2 * n + 3 := by
          rw [hg (n + 1), if_pos (by omega)]
          omega
        have hp2n : p (2 * n) := (hp_iff _).mpr (Or.inr (Or.inr (by omega)))
        have hnp1 : ¬ p (2 * n + 1) := by
          intro hh
          have hh2 := (hp_iff _).mp hh
          omega
        have hnp2 : ¬ p (2 * n + 2) := by
          intro hh
          have hh2 := (hp_iff _).mp hh
          omega
        constructor
        · rw [hgs]
          exact (hp_iff _).mpr (Or.inl (by omega))
        · rw [hgs, show 2 * n + 3 = (2 * n + 2) + 1 by omega, hcount_succ, if_neg hnp2, show 2 * n + 2 = (2 * n + 1) + 1 by omega, hcount_succ, if_neg hnp1, hcount_succ, if_pos hp2n, ← hgn, ihc]
  have hnth : ∀ n, Nat.nth p n = g n := by
    intro n
    obtain ⟨hp_gn, hc_gn⟩ := hkey n
    have h : Nat.nth p (Nat.count p (g n)) = g n := by
      first
        | exact Nat.nth_count hp_gn
        | exact Nat.nth_count (p := p) (n := g n) hp_gn
        | exact Nat.nth_count_of_infinite hp_gn
    rw [hc_gn] at h
    exact h
  have hb : ∀ n, P292911758985986532.a n = (g n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn4 : n < 4
    · have hlen : n < ([1, 2, 4, 7] : List ℤ).length := by
        show n < 4
        exact hn4
      have hseed := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
      interval_cases n <;> simp [P292911758985986532.a, hseed, hg]
    · have hge : 4 ≤ n := by omega
      have hlen : ([1, 2, 4, 7] : List ℤ).length ≤ n := by
        show 4 ≤ n
        omega
      have hstep := SequenceMachineLib.rec_of_le ([1, 2, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
      have hb_eq : P292911758985986532.a n = P292911758985986532.a (n - 1) + P292911758985986532.a (n - 3) - P292911758985986532.a (n - 4) := by
        unfold P292911758985986532.a
        rw [hstep]
        simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
      rw [hb_eq, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
        omega
      rcases hcases with hn | hn | hn
      · rw [hg n, hg (n - 1), hg (n - 3), hg (n - 4), if_pos hn, if_neg (show (n - 1) % 3 ≠ 0 by omega), if_pos (show (n - 3) % 3 = 0 by omega), if_neg (show (n - 4) % 3 ≠ 0 by omega)]
        omega
      · rw [hg n, hg (n - 1), hg (n - 3), hg (n - 4), if_neg (show n % 3 ≠ 0 by omega), if_pos (show (n - 1) % 3 = 0 by omega), if_neg (show (n - 3) % 3 ≠ 0 by omega), if_pos (show (n - 4) % 3 = 0 by omega)]
        omega
      · rw [hg n, hg (n - 1), hg (n - 3), hg (n - 4), if_neg (show n % 3 ≠ 0 by omega), if_neg (show (n - 1) % 3 ≠ 0 by omega), if_neg (show (n - 3) % 3 ≠ 0 by omega), if_neg (show (n - 4) % 3 ≠ 0 by omega)]
        omega
  intro n
  have ha_eq : P562262638443292040.a n = g n := by
    have h1 : P562262638443292040.a n = Nat.nth p n := by
      simp only [P562262638443292040.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hpdef]
    rw [h1, hnth n]
  have hRhs : A047236 (n + 1) = (g n : ℤ) := by
    simp only [A047236, Nat.add_sub_cancel]
    exact hb n
  rw [ha_eq, hRhs]
