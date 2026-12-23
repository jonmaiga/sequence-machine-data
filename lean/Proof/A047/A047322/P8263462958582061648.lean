import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(n+2)%7+n-1, n+3]` -/
theorem A047322.P8263462958582061648.correct : A047322.P8263462958582061648.Spec := by
  intro n
  have hb0 : P466462821680906753.a 0 = 0 := by
    simp [P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P466462821680906753.a 1 = 1 := by
    simp [P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P466462821680906753.a 2 = 5 := by
    simp [P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hb3 : P466462821680906753.a 3 = 6 := by
    simp [P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hb4 : P466462821680906753.a 4 = 7 := by
    simp [P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hb_rec : ∀ m, 5 ≤ m →
      P466462821680906753.a m =
        P466462821680906753.a (m - 1) + P466462821680906753.a (m - 4) -
          P466462821680906753.a (m - 5) := by
    intro m hm
    have hlen : ([0, 1, 5, 6, 7] : List ℤ).length ≤ m := hm
    unfold P466462821680906753.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show m - 1 < m by omega), if_pos (show m - 4 < m by omega),
      if_pos (show m - 5 < m by omega)]
  have Hb : ∀ k,
      P466462821680906753.a (4 * k) = ((7 * k : ℕ) : ℤ) ∧
      P466462821680906753.a (4 * k + 1) = ((7 * k + 1 : ℕ) : ℤ) ∧
      P466462821680906753.a (4 * k + 2) = ((7 * k + 5 : ℕ) : ℤ) ∧
      P466462821680906753.a (4 * k + 3) = ((7 * k + 6 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hb0, hb1, hb2, hb3]
      by_cases hk1 : k = 1
      · subst hk1
        have hb5 : P466462821680906753.a 5 = 8 := by
          rw [hb_rec 5 (by norm_num)]
          norm_num [hb4, hb1, hb0]
        have hb6 : P466462821680906753.a 6 = 12 := by
          rw [hb_rec 6 (by norm_num)]
          norm_num [hb5, hb2, hb1]
        have hb7 : P466462821680906753.a 7 = 13 := by
          rw [hb_rec 7 (by norm_num)]
          norm_num [hb6, hb3, hb2]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hb4, hb5, hb6, hb7]
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have IH1 := IH (k' + 1) (by omega)
        have IH0 := IH k' (by omega)
        obtain ⟨ih10, ih11, ih12, ih13⟩ := IH1
        obtain ⟨ih00, ih01, ih02, ih03⟩ := IH0
        have h0 : P466462821680906753.a (4 * (k' + 2)) =
            ((7 * (k' + 2) : ℕ) : ℤ) := by
          have hr := hb_rec (4 * (k' + 2)) (by omega)
          have e1 : 4 * (k' + 2) - 1 = 4 * (k' + 1) + 3 := by omega
          have e4 : 4 * (k' + 2) - 4 = 4 * (k' + 1) := by omega
          have e5 : 4 * (k' + 2) - 5 = 4 * k' + 3 := by omega
          rw [e1, e4, e5, ih13, ih10, ih03] at hr
          rw [hr]
          push_cast
          ring
        have h1 : P466462821680906753.a (4 * (k' + 2) + 1) =
            ((7 * (k' + 2) + 1 : ℕ) : ℤ) := by
          have hr := hb_rec (4 * (k' + 2) + 1) (by omega)
          have e1 : 4 * (k' + 2) + 1 - 1 = 4 * (k' + 2) := by omega
          have e4 : 4 * (k' + 2) + 1 - 4 = 4 * (k' + 1) + 1 := by omega
          have e5 : 4 * (k' + 2) + 1 - 5 = 4 * (k' + 1) := by omega
          rw [e1, e4, e5, h0, ih11, ih10] at hr
          rw [hr]
          push_cast
          ring
        have h2 : P466462821680906753.a (4 * (k' + 2) + 2) =
            ((7 * (k' + 2) + 5 : ℕ) : ℤ) := by
          have hr := hb_rec (4 * (k' + 2) + 2) (by omega)
          have e1 : 4 * (k' + 2) + 2 - 1 = 4 * (k' + 2) + 1 := by omega
          have e4 : 4 * (k' + 2) + 2 - 4 = 4 * (k' + 1) + 2 := by omega
          have e5 : 4 * (k' + 2) + 2 - 5 = 4 * (k' + 1) + 1 := by omega
          rw [e1, e4, e5, h1, ih12, ih11] at hr
          rw [hr]
          push_cast
          ring
        have h3 : P466462821680906753.a (4 * (k' + 2) + 3) =
            ((7 * (k' + 2) + 6 : ℕ) : ℤ) := by
          have hr := hb_rec (4 * (k' + 2) + 3) (by omega)
          have e1 : 4 * (k' + 2) + 3 - 1 = 4 * (k' + 2) + 2 := by omega
          have e4 : 4 * (k' + 2) + 3 - 4 = 4 * (k' + 1) + 3 := by omega
          have e5 : 4 * (k' + 2) + 3 - 5 = 4 * (k' + 1) + 2 := by omega
          rw [e1, e4, e5, h2, ih13, ih12] at hr
          rw [hr]
          push_cast
          ring
        exact ⟨h0, h1, h2, h3⟩
  have hres : ∀ k s : ℕ, s < 7 → (7 * k + s) % 7 = s := by
    intro k s hs
    omega
  have Hc : ∀ k,
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k) = 4 * k ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 1) = 4 * k + 1 ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 2) = 4 * k + 2 ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 5) = 4 * k + 2 ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 6) = 4 * k + 3 ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 7) = 4 * k + 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    | succ k IH =>
      obtain ⟨c0, c1, c2, c5, c6, c7⟩ := IH
      have step_true : ∀ n,
          (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) n →
          Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (n + 1) =
            Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) n + 1 := by
        intro n hn
        rw [Nat.count_succ]
        simp [hn]
      have step_false : ∀ n,
          ¬ (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) n →
          Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (n + 1) =
            Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) n := by
        intro n hn
        rw [Nat.count_succ]
        simp [hn]
      have ht0 : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1)) := by
        show (7 * (k + 1)) % 7 = 0 ∨ (7 * (k + 1)) % 7 = 1 ∨
          (7 * (k + 1)) % 7 = 5 ∨ (7 * (k + 1)) % 7 = 6
        left
        omega
      have ht1 : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1) + 1) := by
        show (7 * (k + 1) + 1) % 7 = 0 ∨ (7 * (k + 1) + 1) % 7 = 1 ∨
          (7 * (k + 1) + 1) % 7 = 5 ∨ (7 * (k + 1) + 1) % 7 = 6
        right
        left
        omega
      have ht5 : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1) + 5) := by
        show (7 * (k + 1) + 5) % 7 = 0 ∨ (7 * (k + 1) + 5) % 7 = 1 ∨
          (7 * (k + 1) + 5) % 7 = 5 ∨ (7 * (k + 1) + 5) % 7 = 6
        right
        right
        left
        omega
      have ht6 : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1) + 6) := by
        show (7 * (k + 1) + 6) % 7 = 0 ∨ (7 * (k + 1) + 6) % 7 = 1 ∨
          (7 * (k + 1) + 6) % 7 = 5 ∨ (7 * (k + 1) + 6) % 7 = 6
        right
        right
        right
        omega
      have hf2 : ¬ (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1) + 2) := by
        show ¬ ((7 * (k + 1) + 2) % 7 = 0 ∨ (7 * (k + 1) + 2) % 7 = 1 ∨
          (7 * (k + 1) + 2) % 7 = 5 ∨ (7 * (k + 1) + 2) % 7 = 6)
        rw [hres (k + 1) 2 (by norm_num)]
        decide
      have hf3 : ¬ (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1) + 3) := by
        show ¬ ((7 * (k + 1) + 3) % 7 = 0 ∨ (7 * (k + 1) + 3) % 7 = 1 ∨
          (7 * (k + 1) + 3) % 7 = 5 ∨ (7 * (k + 1) + 3) % 7 = 6)
        rw [hres (k + 1) 3 (by norm_num)]
        decide
      have hf4 : ¬ (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (k + 1) + 4) := by
        show ¬ ((7 * (k + 1) + 4) % 7 = 0 ∨ (7 * (k + 1) + 4) % 7 = 1 ∨
          (7 * (k + 1) + 4) % 7 = 5 ∨ (7 * (k + 1) + 4) % 7 = 6)
        rw [hres (k + 1) 4 (by norm_num)]
        decide
      have g0 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1)) = 4 * (k + 1) := by
        have e : 7 * (k + 1) = 7 * k + 7 := by ring
        rw [e, c7]
        ring
      have g1 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 1) = 4 * (k + 1) + 1 := by
        rw [step_true _ ht0, g0]
      have g2 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 2) = 4 * (k + 1) + 2 := by
        rw [step_true _ ht1, g1]
      have g3 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 3) = 4 * (k + 1) + 2 := by
        rw [show 7 * (k + 1) + 3 = (7 * (k + 1) + 2) + 1 by ring, step_false _ hf2, g2]
      have g4 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 4) = 4 * (k + 1) + 2 := by
        rw [show 7 * (k + 1) + 4 = (7 * (k + 1) + 3) + 1 by ring, step_false _ hf3, g3]
      have g5 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 5) = 4 * (k + 1) + 2 := by
        rw [show 7 * (k + 1) + 5 = (7 * (k + 1) + 4) + 1 by ring, step_false _ hf4, g4]
      have g6 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 6) = 4 * (k + 1) + 3 := by
        rw [show 7 * (k + 1) + 6 = (7 * (k + 1) + 5) + 1 by ring, step_true _ ht5, g5]
      have g7 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (7 * (k + 1) + 7) = 4 * (k + 1) + 4 := by
        rw [show 7 * (k + 1) + 7 = (7 * (k + 1) + 6) + 1 by ring, step_true _ ht6, g6]
      exact ⟨g0, g1, g2, g5, g6, g7⟩
  have hp_iff : ∀ j, P8263462958582061648.f1 j < (P8263462958582061648.f2 j : ℤ) ↔
      (j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) := by
    intro j
    simp only [P8263462958582061648.f1, P8263462958582061648.f2,
      SequenceMachineLib.memo_apply]
    have key1 : (((j + 2) % 7 : ℕ) : ℤ) + ((j : ℤ) - 1) < ((j + 3 : ℕ) : ℤ) ↔
        (j + 2) % 7 < 4 := by
      push_cast
      omega
    have key2 : (j + 2) % 7 < 4 ↔
        (j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) := by
      omega
    exact key1.trans key2
  have hnth_congr : ∀ (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (k : ℕ),
      (∀ j, p j ↔ q j) →
      SequenceMachineLib.nth p k = SequenceMachineLib.nth q k := by
    intro p q ip iq k h
    have hpq : p = q := funext fun j => propext (h j)
    subst hpq
    have hi : ip = iq := Subsingleton.elim _ _
    cases hi
    rfl
  have hRHS : A047322 (n + 1) = P466462821680906753.a n := by
    simp [A047322]
  have hLHS : P8263462958582061648.a n =
      SequenceMachineLib.nth
        (fun j => P8263462958582061648.f1 j < (P8263462958582061648.f2 j : ℤ)) n := by
    simp only [P8263462958582061648.a, SequenceMachineLib.memo_apply]
  rw [hLHS, hRHS, hnth_congr _ _ n hp_iff, SequenceMachineLib.nth_eq]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · have ht : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k) := by
      show (7 * k) % 7 = 0 ∨ (7 * k) % 7 = 1 ∨ (7 * k) % 7 = 5 ∨ (7 * k) % 7 = 6
      left
      omega
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (4 * k + 0) = 7 * k := by
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k)) =
          7 * k := Nat.nth_count ht
      rw [(Hc k).1] at h
      exact h
    rw [hnth]
    simp only [add_zero]
    exact ((Hb k).1).symm
  · have ht : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 1) := by
      show (7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 1 ∨
        (7 * k + 1) % 7 = 5 ∨ (7 * k + 1) % 7 = 6
      right
      left
      omega
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (4 * k + 1) = 7 * k + 1 := by
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
            (7 * k + 1)) = 7 * k + 1 := Nat.nth_count ht
      rw [(Hc k).2.1] at h
      exact h
    rw [hnth]
    exact ((Hb k).2.1).symm
  · have ht : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 5) := by
      show (7 * k + 5) % 7 = 0 ∨ (7 * k + 5) % 7 = 1 ∨
        (7 * k + 5) % 7 = 5 ∨ (7 * k + 5) % 7 = 6
      right
      right
      left
      omega
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (4 * k + 2) = 7 * k + 5 := by
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
            (7 * k + 5)) = 7 * k + 5 := Nat.nth_count ht
      rw [(Hc k).2.2.2.1] at h
      exact h
    rw [hnth]
    exact ((Hb k).2.2.1).symm
  · have ht : (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * k + 6) := by
      show (7 * k + 6) % 7 = 0 ∨ (7 * k + 6) % 7 = 1 ∨
        (7 * k + 6) % 7 = 5 ∨ (7 * k + 6) % 7 = 6
      right
      right
      right
      omega
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (4 * k + 3) = 7 * k + 6 := by
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 5 ∨ j % 7 = 6)
            (7 * k + 6)) = 7 * k + 6 := Nat.nth_count ht
      rw [(Hc k).2.2.2.2.1] at h
      exact h
    rw [hnth]
    exact ((Hb k).2.2.2).symm
