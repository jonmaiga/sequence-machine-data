import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[2^((n+1)%3)]-1]+1` -/
theorem A047366.P580859076048013450.correct : A047366.P580859076048013450.Spec := by
  classical
  have hf2vals : ∀ k : ℕ, P580859076048013450.f2 (3 * k) = 2 ∧
      P580859076048013450.f2 (3 * k + 1) = 4 ∧
      P580859076048013450.f2 (3 * k + 2) = 1 := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · simp only [P580859076048013450.f2, SequenceMachineLib.memo_apply]
      rw [show (3 * k + 1) % 3 = 1 by omega]
      norm_num
    · simp only [P580859076048013450.f2, SequenceMachineLib.memo_apply]
      rw [show (3 * k + 1 + 1) % 3 = 2 by omega]
      norm_num
    · simp only [P580859076048013450.f2, SequenceMachineLib.memo_apply]
      rw [show (3 * k + 2 + 1) % 3 = 0 by omega]
      norm_num
  have hstep_f1 : ∀ n : ℕ, P580859076048013450.f1 (n + 1) =
      P580859076048013450.f1 n + (P580859076048013450.f2 (n + 1) : ℤ) := by
    intro n
    simp only [P580859076048013450.f1, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hf10 : P580859076048013450.f1 0 = 1 := by
    simp only [P580859076048013450.f1, SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ, (hf2vals 0).1]
  have hf11 : P580859076048013450.f1 1 = 5 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hstep_f1 0, hf10]
    simp [(hf2vals 0).2.1]
  have hf12 : P580859076048013450.f1 2 = 6 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hstep_f1 1, hf11]
    simp [(hf2vals 0).2.2]
  have hf1block : ∀ k : ℕ, P580859076048013450.f1 (3 * k) = 7 * (k : ℤ) + 1 ∧
      P580859076048013450.f1 (3 * k + 1) = 7 * (k : ℤ) + 5 ∧
      P580859076048013450.f1 (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [hf10, hf11, hf12]
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have e0 := hstep_f1 (3 * k + 2)
      rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, (hf2vals (k + 1)).1, h2] at e0
      have s0 : P580859076048013450.f1 (3 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [e0]
        push_cast
        ring
      have e1 := hstep_f1 (3 * (k + 1))
      rw [(hf2vals (k + 1)).2.1, s0] at e1
      have s1 : P580859076048013450.f1 (3 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        rw [e1]
        push_cast
        ring
      have e2 := hstep_f1 (3 * (k + 1) + 1)
      rw [(hf2vals (k + 1)).2.2, s1] at e2
      have s2 : P580859076048013450.f1 (3 * (k + 1) + 2) =
          7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [e2]
        push_cast
        ring
      exact ⟨s0, s1, s2⟩
  have Hp : ∀ x : ℕ, (∀ j, P580859076048013450.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      by_cases hgood : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4
      · exact hgood
      · exfalso
        have hxmod : x % 7 = 1 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
        rcases hxmod with hm | hm | hm
        · apply hx (3 * (x / 7))
          rw [(hf1block (x / 7)).1]
          have hxeq : x = 7 * (x / 7) + 1 := by omega
          exact_mod_cast hxeq.symm
        · apply hx (3 * (x / 7) + 1)
          rw [(hf1block (x / 7)).2.1]
          have hxeq : x = 7 * (x / 7) + 5 := by omega
          exact_mod_cast hxeq.symm
        · apply hx (3 * (x / 7) + 2)
          rw [(hf1block (x / 7)).2.2]
          have hxeq : x = 7 * (x / 7) + 6 := by omega
          exact_mod_cast hxeq.symm
    · intro hx j hj
      have hj3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hj3 with hm | hm | hm
      · have hjeq : j = 3 * (j / 3) := by omega
        rw [hjeq, (hf1block (j / 3)).1] at hj
        have hxnat : x = 7 * (j / 3) + 1 := by exact_mod_cast hj.symm
        rcases hx with hx | hx | hx | hx <;> omega
      · have hjeq : j = 3 * (j / 3) + 1 := by omega
        rw [hjeq, (hf1block (j / 3)).2.1] at hj
        have hxnat : x = 7 * (j / 3) + 5 := by exact_mod_cast hj.symm
        rcases hx with hx | hx | hx | hx <;> omega
      · have hjeq : j = 3 * (j / 3) + 2 := by omega
        rw [hjeq, (hf1block (j / 3)).2.2] at hj
        have hxnat : x = 7 * (j / 3) + 6 := by exact_mod_cast hj.symm
        rcases hx with hx | hx | hx | hx <;> omega
  have hpq : (fun x : ℕ => ∀ j, P580859076048013450.f1 j ≠ (x : ℤ)) =
      (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) := by
    funext x
    exact propext (Hp x)
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q],
      p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq' k
    subst hpq'
    congr
  have hcount7 : ∀ m : ℕ,
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 7) =
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) m + 4 := by
    intro m
    have hstep : ∀ t : ℕ,
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (t + 1) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) t +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) t then 1 else 0) := by
      intro t
      rw [Nat.count_succ]
    have hsum : (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) m then 1 else 0) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 1) then 1 else 0) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 2) then 1 else 0) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 3) then 1 else 0) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 4) then 1 else 0) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 5) then 1 else 0) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 6) then 1 else 0) = 4 := by
      have hlt : m % 7 < 7 := Nat.mod_lt _ (by norm_num)
      have hc : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨
          m % 7 = 5 ∨ m % 7 = 6 := by omega
      have r1 : (m + 1) % 7 = (m % 7 + 1) % 7 := by omega
      have r2 : (m + 2) % 7 = (m % 7 + 2) % 7 := by omega
      have r3 : (m + 3) % 7 = (m % 7 + 3) % 7 := by omega
      have r4 : (m + 4) % 7 = (m % 7 + 4) % 7 := by omega
      have r5 : (m + 5) % 7 = (m % 7 + 5) % 7 := by omega
      have r6 : (m + 6) % 7 = (m % 7 + 6) % 7 := by omega
      rcases hc with hm | hm | hm | hm | hm | hm | hm <;>
        simp only [r1, r2, r3, r4, r5, r6, hm] <;> decide
    have e1 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 1) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) m +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) m then 1 else 0) :=
      hstep m
    have e2 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 2) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 1) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 1) then 1 else 0) :=
      hstep (m + 1)
    have e3 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 3) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 2) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 2) then 1 else 0) :=
      hstep (m + 2)
    have e4 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 4) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 3) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 3) then 1 else 0) :=
      hstep (m + 3)
    have e5 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 5) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 4) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 4) then 1 else 0) :=
      hstep (m + 4)
    have e6 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 6) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 5) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 5) then 1 else 0) :=
      hstep (m + 5)
    have e7 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 7) =
        Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 6) +
        (if (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 6) then 1 else 0) :=
      hstep (m + 6)
    omega
  have hinf : {x : ℕ | (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) x}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k)
    · intro a b hab
      dsimp at hab
      omega
    · intro k
      show (7 * k) % 7 = 0 ∨ (7 * k) % 7 = 2 ∨ (7 * k) % 7 = 3 ∨ (7 * k) % 7 = 4
      left
      omega
  have hnthshift : ∀ n : ℕ,
      Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (n + 4) =
      Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) n + 7 := by
    intro n
    set m := Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) n with hm
    have hmem : (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) m :=
      Nat.nth_mem_of_infinite hinf n
    have hcountm : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) m = n :=
      Nat.count_nth_of_infinite hinf n
    have hmem7 : (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 7) := by
      show (m + 7) % 7 = 0 ∨ (m + 7) % 7 = 2 ∨ (m + 7) % 7 = 3 ∨ (m + 7) % 7 = 4
      rw [show (m + 7) % 7 = m % 7 by omega]
      exact hmem
    have hcount7m : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (m + 7) =
        n + 4 := by
      rw [hcount7 m, hcountm]
    have hnth := Nat.nth_count (p := fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) hmem7
    rw [hcount7m] at hnth
    exact hnth
  have hb0 : Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 0 = 0 := by
    have h := Nat.nth_count (p := fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4)
      (show (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 0 by decide)
    rwa [show Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 0 = 0 by decide] at h
  have hb1 : Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 1 = 2 := by
    have h := Nat.nth_count (p := fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4)
      (show (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 2 by decide)
    rwa [show Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 2 = 1 by decide] at h
  have hb2 : Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 2 = 3 := by
    have h := Nat.nth_count (p := fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4)
      (show (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 3 by decide)
    rwa [show Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 3 = 2 by decide] at h
  have hb3 : Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 3 = 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4)
      (show (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 4 by decide)
    rwa [show Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) 4 = 3 by decide] at h
  have hT0 : P18253139428526097178.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([1, 3, 4, 5, 8] : List ℤ).length by decide)
    simpa [P18253139428526097178.a] using h
  have hT1 : P18253139428526097178.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([1, 3, 4, 5, 8] : List ℤ).length by decide)
    simpa [P18253139428526097178.a] using h
  have hT2 : P18253139428526097178.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([1, 3, 4, 5, 8] : List ℤ).length by decide)
    simpa [P18253139428526097178.a] using h
  have hT3 : P18253139428526097178.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([1, 3, 4, 5, 8] : List ℤ).length by decide)
    simpa [P18253139428526097178.a] using h
  have hT4 : P18253139428526097178.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([1, 3, 4, 5, 8] : List ℤ).length by decide)
    simpa [P18253139428526097178.a] using h
  have hTrec : ∀ n : ℕ, 5 ≤ n → P18253139428526097178.a n =
      P18253139428526097178.a (n - 1) + P18253139428526097178.a (n - 4) -
      P18253139428526097178.a (n - 5) := by
    intro n hn
    have hlen : ([1, 3, 4, 5, 8] : List ℤ).length ≤ n := by
      have h5 : ([1, 3, 4, 5, 8] : List ℤ).length = 5 := rfl
      omega
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simp only [P18253139428526097178.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h2, h3]
  have hTshift : ∀ n : ℕ, P18253139428526097178.a (n + 4) =
      P18253139428526097178.a n + 7 := by
    intro n
    induction n with
    | zero => simp [hT4, hT0]
    | succ n ih =>
      have hrec := hTrec (n + 5) (by omega)
      rw [show n + 5 - 1 = n + 4 by omega, show n + 5 - 4 = n + 1 by omega,
        show n + 5 - 5 = n by omega] at hrec
      rw [show n + 1 + 4 = n + 5 by omega, hrec, ih]
      ring
  have hbase : ∀ r : ℕ, r < 4 → P18253139428526097178.a r =
      (Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) r : ℤ) + 1 := by
    intro r hr
    interval_cases r
    · rw [hT0, hb0]; norm_num
    · rw [hT1, hb1]; norm_num
    · rw [hT2, hb2]; norm_num
    · rw [hT3, hb3]; norm_num
  have hkey4 : ∀ k r : ℕ, r < 4 → P18253139428526097178.a (4 * k + r) =
      (Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) (4 * k + r) : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      intro r hr
      simpa using hbase r hr
    | succ k ih =>
      intro r hr
      rw [show 4 * (k + 1) + r = (4 * k + r) + 4 by ring,
        hTshift (4 * k + r), ih r hr, hnthshift (4 * k + r)]
      push_cast
      ring
  have hkey : ∀ n : ℕ, P18253139428526097178.a n =
      (Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) n : ℤ) + 1 := by
    intro n
    have h := hkey4 (n / 4) (n % 4) (Nat.mod_lt n (by norm_num))
    rwa [show 4 * (n / 4) + n % 4 = n by omega] at h
  intro n
  have hA : A047366 (n + 1) = P18253139428526097178.a n := rfl
  rw [hA, hkey n]
  simp only [P580859076048013450.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [nth_congr hpq n]
  push_cast
  ring
