import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(n+1)%5+n, n+2]` -/
theorem A047208.P14601941104323682186.correct : A047208.P14601941104323682186.Spec := by
  intro n
  set p : ℕ → Prop := fun j => A047208.P14601941104323682186.f1 j <
    A047208.P14601941104323682186.f2 j with hpdef
  set b : ℕ → ℕ := A047208.P14497428806713299572.a with hbdef
  have hpchar : ∀ j, p j ↔ j % 5 = 0 ∨ j % 5 = 4 := by
    intro j
    show (A047208.P14601941104323682186.f1 j <
      A047208.P14601941104323682186.f2 j) ↔ j % 5 = 0 ∨ j % 5 = 4
    simp only [A047208.P14601941104323682186.f1,
      A047208.P14601941104323682186.f2, SequenceMachineLib.memo_apply]
    omega
  have hb0 : b 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := 0) (by decide)
    simpa [hbdef, A047208.P14497428806713299572.a] using h
  have hb1 : b 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := 1) (by decide)
    simpa [hbdef, A047208.P14497428806713299572.a] using h
  have hb_succ : ∀ m, b (m + 2) = b m + 5 := by
    intro m
    have hlen : ([0, 4] : List ℕ).length ≤ m + 2 := Nat.le_add_left 2 m
    have h := SequenceMachineLib.rec_of_le ([0, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := m + 2) hlen
    have hlt : m < m + 2 := by omega
    show SequenceMachineLib.rec ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (m + 2) =
      SequenceMachineLib.rec ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) m + 5
    rw [h]
    simp [hlt]
  have expand5 : ∀ x, Nat.count p (x + 5) = Nat.count p x +
      (if p x then 1 else 0) + (if p (x + 1) then 1 else 0) +
      (if p (x + 2) then 1 else 0) + (if p (x + 3) then 1 else 0) +
      (if p (x + 4) then 1 else 0) := by
    intro x
    have e5 : x + 5 = (x + 4) + 1 := by omega
    have e4 : x + 4 = (x + 3) + 1 := by omega
    have e3 : x + 3 = (x + 2) + 1 := by omega
    have e2 : x + 2 = (x + 1) + 1 := by omega
    rw [e5, Nat.count_succ, e4, Nat.count_succ, e3, Nat.count_succ, e2,
      Nat.count_succ, Nat.count_succ] <;> rfl
  have expand4 : Nat.count p 4 = Nat.count p 0 +
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
      (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
    have e4 : (4 : ℕ) = 3 + 1 := by omega
    have e3 : (3 : ℕ) = 2 + 1 := by omega
    have e2 : (2 : ℕ) = 1 + 1 := by omega
    rw [e4, Nat.count_succ, e3, Nat.count_succ, e2, Nat.count_succ,
      Nat.count_succ] <;> rfl
  have hcount5 : ∀ x, x % 5 = 0 ∨ x % 5 = 4 →
      Nat.count p (x + 5) = Nat.count p x + 2 := by
    intro x hx
    rcases hx with hx | hx
    · have hpx0 : p x := (hpchar x).mpr (Or.inl hx)
      have hpx4 : p (x + 4) := (hpchar (x + 4)).mpr (Or.inr (by omega))
      have hpx1 : ¬ p (x + 1) := by
        intro h
        rcases (hpchar (x + 1)).mp h with h2 | h2 <;> omega
      have hpx2 : ¬ p (x + 2) := by
        intro h
        rcases (hpchar (x + 2)).mp h with h2 | h2 <;> omega
      have hpx3 : ¬ p (x + 3) := by
        intro h
        rcases (hpchar (x + 3)).mp h with h2 | h2 <;> omega
      rw [expand5 x]
      simp [hpx0, hpx1, hpx2, hpx3, hpx4] <;> omega
    · have hpx0 : p x := (hpchar x).mpr (Or.inr hx)
      have hpx1 : p (x + 1) := (hpchar (x + 1)).mpr (Or.inl (by omega))
      have hpx2 : ¬ p (x + 2) := by
        intro h
        rcases (hpchar (x + 2)).mp h with h2 | h2 <;> omega
      have hpx3 : ¬ p (x + 3) := by
        intro h
        rcases (hpchar (x + 3)).mp h with h2 | h2 <;> omega
      have hpx4 : ¬ p (x + 4) := by
        intro h
        rcases (hpchar (x + 4)).mp h with h2 | h2 <;> omega
      rw [expand5 x]
      simp [hpx0, hpx1, hpx2, hpx3, hpx4] <;> omega
  have hcount4 : Nat.count p 4 = 1 := by
    have hp0 : p 0 := (hpchar 0).mpr (Or.inl rfl)
    have hp1 : ¬ p 1 := by
      intro h
      rcases (hpchar 1).mp h with h2 | h2 <;> omega
    have hp2 : ¬ p 2 := by
      intro h
      rcases (hpchar 2).mp h with h2 | h2 <;> omega
    have hp3 : ¬ p 3 := by
      intro h
      rcases (hpchar 3).mp h with h2 | h2 <;> omega
    rw [expand4]
    simp [hp0, hp1, hp2, hp3]
  have key : ∀ n, (b n % 5 = 0 ∨ b n % 5 = 4) ∧ Nat.count p (b n) = n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn0 : n = 0
    · subst hn0
      rw [hb0]
      exact ⟨Or.inl rfl, by simp⟩
    · by_cases hn1 : n = 1
      · subst hn1
        rw [hb1]
        exact ⟨Or.inr rfl, hcount4⟩
      · have hex : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨m, rfl⟩ := hex
        obtain ⟨ihmod, ihcount⟩ := IH m (by omega)
        rw [hb_succ m]
        refine ⟨?_, ?_⟩
        · omega
        · rw [hcount5 _ ihmod, ihcount]
  have hnth : ∀ n, Nat.nth p n = b n := by
    intro n
    have hpc : p (b n) := (hpchar (b n)).mpr (key n).1
    have h : Nat.nth p (Nat.count p (b n)) = b n := by
      apply Nat.nth_count
      exact hpc
    rw [(key n).2] at h
    exact h
  have ha : A047208.P14601941104323682186.a n = b n := by
    simp only [A047208.P14601941104323682186.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  have hR : A047208 (n + 1) = (b n : ℤ) := by
    simp [A047208, ← hbdef]
  rw [ha, hR]
