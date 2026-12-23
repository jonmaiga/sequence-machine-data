import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[7-a(n-1)]]` with `a(0)=4, a(1)=1` -/
theorem A047287.P13740703482225463156.correct : A047287.P13740703482225463156.Spec := by
  classical
  set p : ℕ → Prop := fun x => ∀ j, P13740703482225463156.f1 j ≠ (x : ℤ) with hpdef
  have hf2_zero : P13740703482225463156.f2 0 = 4 := by
    have h0 := SequenceMachineLib.rec_of_lt ([4, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 0) (by simp)
    unfold P13740703482225463156.f2
    rw [h0]
    simp
  have hf2_one : P13740703482225463156.f2 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt ([4, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := 1) (by simp)
    unfold P13740703482225463156.f2
    rw [h1]
    simp
  have hf2_step : ∀ n, P13740703482225463156.f2 (n + 2) = 7 - P13740703482225463156.f2 (n + 1) := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([4, 1] : List ℤ) (fun n f2 => 7 - f2 (n - 1)) (n := n + 2) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P13740703482225463156.f2
    rw [hrec]
    simp
  have hf2_two : P13740703482225463156.f2 2 = 6 := by
    have h := hf2_step 0
    simp only [zero_add] at h
    rw [h, hf2_one]
    norm_num
  have hf2_form : ∀ k, P13740703482225463156.f2 (2 * k + 1) = 1 ∧ P13740703482225463156.f2 (2 * k + 2) = 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hf2_one
      · simpa using hf2_two
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hodd : P13740703482225463156.f2 (2 * (k + 1) + 1) = 1 := by
        have h := hf2_step (2 * k + 1)
        rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h
        rw [h, ih2]
        norm_num
      have heven : P13740703482225463156.f2 (2 * (k + 1) + 2) = 6 := by
        have h := hf2_step (2 * k + 2)
        rw [show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by ring, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring] at h
        rw [h, hodd]
        norm_num
      exact ⟨hodd, heven⟩
  have hf1_eqn : ∀ n, P13740703482225463156.f1 n = ∑ j ∈ Finset.range (n + 1), P13740703482225463156.f2 j := by
    intro n
    unfold P13740703482225463156.f1
    simp only [SequenceMachineLib.memo_apply]
  have hf1_step : ∀ n, P13740703482225463156.f1 (n + 1) = P13740703482225463156.f1 n + P13740703482225463156.f2 (n + 1) := by
    intro n
    rw [hf1_eqn (n + 1), Finset.sum_range_succ, ← hf1_eqn n]
  have hf1_zero : P13740703482225463156.f1 0 = 4 := by
    rw [hf1_eqn]
    simp [hf2_zero]
  have hf1_one : P13740703482225463156.f1 1 = 5 := by
    have h := hf1_step 0
    simp only [zero_add] at h
    rw [h, hf1_zero, hf2_one]
    norm_num
  have hf1_form : ∀ k, P13740703482225463156.f1 (2 * k) = 7 * (k : ℤ) + 4 ∧ P13740703482225463156.f1 (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hf1_zero
      · simpa using hf1_one
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hf2at : P13740703482225463156.f2 (2 * (k + 1)) = 6 := by
        have hf := (hf2_form k).2
        rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at hf
      have heven : P13740703482225463156.f1 (2 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) + 4 := by
        have h := hf1_step (2 * k + 1)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h
        rw [h, ih1, hf2at]
        push_cast
        ring
      have hodd : P13740703482225463156.f1 (2 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        have h := hf1_step (2 * (k + 1))
        rw [h, heven, (hf2_form (k + 1)).1]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hp_iff : ∀ x, p x ↔ x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      have hx' : ∀ j, P13740703482225463156.f1 j ≠ (x : ℤ) := hx
      rcases (show x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 by omega) with hm | hm | hm | hm | hm | hm | hm
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
      · exfalso
        apply hx' (2 * (x / 7))
        rw [(hf1_form (x / 7)).1]
        have hNat : x = 7 * (x / 7) + 4 := by omega
        have hcast : (x : ℤ) = ((7 * (x / 7) + 4 : ℕ) : ℤ) := by exact_mod_cast hNat
        rw [hcast]
        push_cast
        ring
      · exfalso
        apply hx' (2 * (x / 7) + 1)
        rw [(hf1_form (x / 7)).2]
        have hNat : x = 7 * (x / 7) + 5 := by omega
        have hcast : (x : ℤ) = ((7 * (x / 7) + 5 : ℕ) : ℤ) := by exact_mod_cast hNat
        rw [hcast]
        push_cast
        ring
      · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
    · intro hx
      show ∀ j, P13740703482225463156.f1 j ≠ (x : ℤ)
      intro j hjeq
      have hdm := Nat.div_add_mod j 2
      have hmodlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
      have hdecomp : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hdecomp with hjj | hjj
      · rw [hjj] at hjeq
        rw [(hf1_form (j / 2)).1] at hjeq
        have hxnat : x = 7 * (j / 2) + 4 := by exact_mod_cast hjeq.symm
        have hm4 : x % 7 = 4 := by omega
        rcases hx with hm | hm | hm | hm | hm <;> omega
      · rw [hjj] at hjeq
        rw [(hf1_form (j / 2)).2] at hjeq
        have hxnat : x = 7 * (j / 2) + 5 := by exact_mod_cast hjeq.symm
        have hm5 : x % 7 = 5 := by omega
        rcases hx with hm | hm | hm | hm | hm <;> omega
  have hp_true_of_mod : ∀ m, m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 6 → p m := by
    intro m hm
    exact (hp_iff m).mpr hm
  have hp_false_of_mod : ∀ m, m % 7 = 4 ∨ m % 7 = 5 → ¬ p m := by
    intro m hm hp
    have h := (hp_iff m).1 hp
    rcases hm with hm | hm <;> rcases h with h | h | h | h | h <;> omega
  have hBseed0 : P1044627375723699757.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by simp)
    unfold P1044627375723699757.a
    rw [h0]
    simp
  have hBseed1 : P1044627375723699757.a 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by simp)
    unfold P1044627375723699757.a
    rw [h1]
    simp
  have hBseed2 : P1044627375723699757.a 2 = 2 := by
    have h2 := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by simp)
    unfold P1044627375723699757.a
    rw [h2]
    simp
  have hBseed3 : P1044627375723699757.a 3 = 3 := by
    have h3 := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by simp)
    unfold P1044627375723699757.a
    rw [h3]
    simp
  have hBseed4 : P1044627375723699757.a 4 = 6 := by
    have h4 := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by simp)
    unfold P1044627375723699757.a
    rw [h4]
    simp
  have hBseed5 : P1044627375723699757.a 5 = 7 := by
    have h5 := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by simp)
    unfold P1044627375723699757.a
    rw [h5]
    simp
  have hBrec : ∀ n, P1044627375723699757.a (n + 6) = P1044627375723699757.a (n + 5) + P1044627375723699757.a (n + 1) - P1044627375723699757.a n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n + 6) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P1044627375723699757.a
    rw [hrec]
    simp
  have hBform : ∀ q, P1044627375723699757.a (5 * q) = 7 * (q : ℤ) ∧ P1044627375723699757.a (5 * q + 1) = 7 * (q : ℤ) + 1 ∧ P1044627375723699757.a (5 * q + 2) = 7 * (q : ℤ) + 2 ∧ P1044627375723699757.a (5 * q + 3) = 7 * (q : ℤ) + 3 ∧ P1044627375723699757.a (5 * q + 4) = 7 * (q : ℤ) + 6 ∧ P1044627375723699757.a (5 * q + 5) = 7 * (q : ℤ) + 7 := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hBseed0
      · simpa using hBseed1
      · simpa using hBseed2
      · simpa using hBseed3
      · simpa using hBseed4
      · simpa using hBseed5
    | succ q ih =>
      obtain ⟨ih0, ih1, ih2, ih3, ih4, ih5⟩ := ih
      have h6 : P1044627375723699757.a (5 * q + 6) = 7 * (q : ℤ) + 8 := by
        have h := hBrec (5 * q)
        rw [h, ih5, ih1, ih0]
        ring
      have h7 : P1044627375723699757.a (5 * q + 7) = 7 * (q : ℤ) + 9 := by
        have h := hBrec (5 * q + 1)
        rw [show 5 * q + 7 = (5 * q + 1) + 6 by ring, h, show (5 * q + 1) + 5 = 5 * q + 6 by ring, show (5 * q + 1) + 1 = 5 * q + 2 by ring, h6, ih2, ih1]
        ring
      have h8 : P1044627375723699757.a (5 * q + 8) = 7 * (q : ℤ) + 10 := by
        have h := hBrec (5 * q + 2)
        rw [show 5 * q + 8 = (5 * q + 2) + 6 by ring, h, show (5 * q + 2) + 5 = 5 * q + 7 by ring, show (5 * q + 2) + 1 = 5 * q + 3 by ring, h7, ih3, ih2]
        ring
      have h9 : P1044627375723699757.a (5 * q + 9) = 7 * (q : ℤ) + 13 := by
        have h := hBrec (5 * q + 3)
        rw [show 5 * q + 9 = (5 * q + 3) + 6 by ring, h, show (5 * q + 3) + 5 = 5 * q + 8 by ring, show (5 * q + 3) + 1 = 5 * q + 4 by ring, h8, ih4, ih3]
        ring
      have h10 : P1044627375723699757.a (5 * q + 10) = 7 * (q : ℤ) + 14 := by
        have h := hBrec (5 * q + 4)
        rw [show 5 * q + 10 = (5 * q + 4) + 6 by ring, h, show (5 * q + 4) + 5 = 5 * q + 9 by ring, show (5 * q + 4) + 1 = 5 * q + 5 by ring, h9, ih5, ih4]
        ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 5 * (q + 1) = 5 * q + 5 by ring, ih5]
        push_cast
        ring
      · rw [show 5 * (q + 1) + 1 = 5 * q + 6 by ring, h6]
        push_cast
        ring
      · rw [show 5 * (q + 1) + 2 = 5 * q + 7 by ring, h7]
        push_cast
        ring
      · rw [show 5 * (q + 1) + 3 = 5 * q + 8 by ring, h8]
        push_cast
        ring
      · rw [show 5 * (q + 1) + 4 = 5 * q + 9 by ring, h9]
        push_cast
        ring
      · rw [show 5 * (q + 1) + 5 = 5 * q + 10 by ring, h10]
        push_cast
        ring
  have hcount_succ_p : ∀ m, p m → Nat.count p (m + 1) = Nat.count p m + 1 := by
    intro m hm
    simp [Nat.count_succ, hm]
  have hcount_succ_not : ∀ m, ¬ p m → Nat.count p (m + 1) = Nat.count p m := by
    intro m hm
    simp [Nat.count_succ, hm]
  have hcount_form : ∀ q, Nat.count p (7 * q) = 5 * q ∧ Nat.count p (7 * q + 1) = 5 * q + 1 ∧ Nat.count p (7 * q + 2) = 5 * q + 2 ∧ Nat.count p (7 * q + 3) = 5 * q + 3 ∧ Nat.count p (7 * q + 6) = 5 * q + 4 ∧ Nat.count p (7 * q + 7) = 5 * q + 5 := by
    intro q
    induction q with
    | zero =>
      have hp0 : p 0 := hp_true_of_mod 0 (by norm_num)
      have hp1 : p 1 := hp_true_of_mod 1 (by norm_num)
      have hp2 : p 2 := hp_true_of_mod 2 (by norm_num)
      have hp3 : p 3 := hp_true_of_mod 3 (by norm_num)
      have hp4 : ¬ p 4 := hp_false_of_mod 4 (by norm_num)
      have hp5 : ¬ p 5 := hp_false_of_mod 5 (by norm_num)
      have hp6 : p 6 := hp_true_of_mod 6 (by norm_num)
      have hc0 : Nat.count p 0 = 0 := by simp
      have hc1 : Nat.count p 1 = 1 := by
        have h := hcount_succ_p 0 hp0
        simpa [hc0] using h
      have hc2 : Nat.count p 2 = 2 := by
        have h := hcount_succ_p 1 hp1
        simpa [hc1] using h
      have hc3 : Nat.count p 3 = 3 := by
        have h := hcount_succ_p 2 hp2
        simpa [hc2] using h
      have hc4 : Nat.count p 4 = 4 := by
        have h := hcount_succ_p 3 hp3
        simpa [hc3] using h
      have hc5 : Nat.count p 5 = 4 := by
        have h := hcount_succ_not 4 hp4
        simpa [hc4] using h
      have hc6 : Nat.count p 6 = 4 := by
        have h := hcount_succ_not 5 hp5
        simpa [hc5] using h
      have hc7 : Nat.count p 7 = 5 := by
        have h := hcount_succ_p 6 hp6
        simpa [hc6] using h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hc0
      · simpa using hc1
      · simpa using hc2
      · simpa using hc3
      · simpa using hc6
      · simpa using hc7
    | succ q ih =>
      obtain ⟨ih0, ih1, ih2, ih3, ih4, ih5⟩ := ih
      have hc8 : Nat.count p (7 * q + 8) = 5 * q + 6 := by
        have h := hcount_succ_p (7 * q + 7) (hp_true_of_mod (7 * q + 7) (show (7 * q + 7) % 7 = 0 ∨ (7 * q + 7) % 7 = 1 ∨ (7 * q + 7) % 7 = 2 ∨ (7 * q + 7) % 7 = 3 ∨ (7 * q + 7) % 7 = 6 by omega))
        rw [show (7 * q + 7) + 1 = 7 * q + 8 by ring] at h
        rw [h, ih5]
      have hc9 : Nat.count p (7 * q + 9) = 5 * q + 7 := by
        have h := hcount_succ_p (7 * q + 8) (hp_true_of_mod (7 * q + 8) (show (7 * q + 8) % 7 = 0 ∨ (7 * q + 8) % 7 = 1 ∨ (7 * q + 8) % 7 = 2 ∨ (7 * q + 8) % 7 = 3 ∨ (7 * q + 8) % 7 = 6 by omega))
        rw [show (7 * q + 8) + 1 = 7 * q + 9 by ring] at h
        rw [h, hc8]
      have hc10 : Nat.count p (7 * q + 10) = 5 * q + 8 := by
        have h := hcount_succ_p (7 * q + 9) (hp_true_of_mod (7 * q + 9) (show (7 * q + 9) % 7 = 0 ∨ (7 * q + 9) % 7 = 1 ∨ (7 * q + 9) % 7 = 2 ∨ (7 * q + 9) % 7 = 3 ∨ (7 * q + 9) % 7 = 6 by omega))
        rw [show (7 * q + 9) + 1 = 7 * q + 10 by ring] at h
        rw [h, hc9]
      have hc11 : Nat.count p (7 * q + 11) = 5 * q + 9 := by
        have h := hcount_succ_p (7 * q + 10) (hp_true_of_mod (7 * q + 10) (show (7 * q + 10) % 7 = 0 ∨ (7 * q + 10) % 7 = 1 ∨ (7 * q + 10) % 7 = 2 ∨ (7 * q + 10) % 7 = 3 ∨ (7 * q + 10) % 7 = 6 by omega))
        rw [show (7 * q + 10) + 1 = 7 * q + 11 by ring] at h
        rw [h, hc10]
      have hc12 : Nat.count p (7 * q + 12) = 5 * q + 9 := by
        have h := hcount_succ_not (7 * q + 11) (hp_false_of_mod (7 * q + 11) (show (7 * q + 11) % 7 = 4 ∨ (7 * q + 11) % 7 = 5 by omega))
        rw [show (7 * q + 11) + 1 = 7 * q + 12 by ring] at h
        rw [h, hc11]
      have hc13 : Nat.count p (7 * q + 13) = 5 * q + 9 := by
        have h := hcount_succ_not (7 * q + 12) (hp_false_of_mod (7 * q + 12) (show (7 * q + 12) % 7 = 4 ∨ (7 * q + 12) % 7 = 5 by omega))
        rw [show (7 * q + 12) + 1 = 7 * q + 13 by ring] at h
        rw [h, hc12]
      have hc14 : Nat.count p (7 * q + 14) = 5 * q + 10 := by
        have h := hcount_succ_p (7 * q + 13) (hp_true_of_mod (7 * q + 13) (show (7 * q + 13) % 7 = 0 ∨ (7 * q + 13) % 7 = 1 ∨ (7 * q + 13) % 7 = 2 ∨ (7 * q + 13) % 7 = 3 ∨ (7 * q + 13) % 7 = 6 by omega))
        rw [show (7 * q + 13) + 1 = 7 * q + 14 by ring] at h
        rw [h, hc13]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 7 * (q + 1) = 7 * q + 7 by ring, ih5]
        ring
      · rw [show 7 * (q + 1) + 1 = 7 * q + 8 by ring, hc8]
        ring
      · rw [show 7 * (q + 1) + 2 = 7 * q + 9 by ring, hc9]
        ring
      · rw [show 7 * (q + 1) + 3 = 7 * q + 10 by ring, hc10]
        ring
      · rw [show 7 * (q + 1) + 6 = 7 * q + 13 by ring, hc13]
        ring
      · rw [show 7 * (q + 1) + 7 = 7 * q + 14 by ring, hc14]
        ring
  have hnth_form : ∀ q, Nat.nth p (5 * q) = 7 * q ∧ Nat.nth p (5 * q + 1) = 7 * q + 1 ∧ Nat.nth p (5 * q + 2) = 7 * q + 2 ∧ Nat.nth p (5 * q + 3) = 7 * q + 3 ∧ Nat.nth p (5 * q + 4) = 7 * q + 6 := by
    intro q
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hcount_form q
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := Nat.nth_count (hp_true_of_mod (7 * q) (show (7 * q) % 7 = 0 ∨ (7 * q) % 7 = 1 ∨ (7 * q) % 7 = 2 ∨ (7 * q) % 7 = 3 ∨ (7 * q) % 7 = 6 by omega))
      rwa [c0] at h
    · have h := Nat.nth_count (hp_true_of_mod (7 * q + 1) (show (7 * q + 1) % 7 = 0 ∨ (7 * q + 1) % 7 = 1 ∨ (7 * q + 1) % 7 = 2 ∨ (7 * q + 1) % 7 = 3 ∨ (7 * q + 1) % 7 = 6 by omega))
      rwa [c1] at h
    · have h := Nat.nth_count (hp_true_of_mod (7 * q + 2) (show (7 * q + 2) % 7 = 0 ∨ (7 * q + 2) % 7 = 1 ∨ (7 * q + 2) % 7 = 2 ∨ (7 * q + 2) % 7 = 3 ∨ (7 * q + 2) % 7 = 6 by omega))
      rwa [c2] at h
    · have h := Nat.nth_count (hp_true_of_mod (7 * q + 3) (show (7 * q + 3) % 7 = 0 ∨ (7 * q + 3) % 7 = 1 ∨ (7 * q + 3) % 7 = 2 ∨ (7 * q + 3) % 7 = 3 ∨ (7 * q + 3) % 7 = 6 by omega))
      rwa [c3] at h
    · have h := Nat.nth_count (hp_true_of_mod (7 * q + 6) (show (7 * q + 6) % 7 = 0 ∨ (7 * q + 6) % 7 = 1 ∨ (7 * q + 6) % 7 = 2 ∨ (7 * q + 6) % 7 = 3 ∨ (7 * q + 6) % 7 = 6 by omega))
      rwa [c4] at h
  have ha_eq : ∀ n, P13740703482225463156.a n = Nat.nth p n := by
    intro n
    unfold P13740703482225463156.a
    simp only [hpdef, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  intro n
  have hA : A047287 (n + 1) = P1044627375723699757.a n := by
    unfold A047287
    simp
  rw [ha_eq n, hA]
  obtain ⟨q, s, hs, hn⟩ : ∃ q s, s < 5 ∧ n = 5 * q + s := ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [hn]
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [add_zero, (hnth_form q).1, (hBform q).1]
    push_cast
    ring
  · rw [(hnth_form q).2.1, (hBform q).2.1]
    push_cast
    ring
  · rw [(hnth_form q).2.2.1, (hBform q).2.2.1]
    push_cast
    ring
  · rw [(hnth_form q).2.2.2.1, (hBform q).2.2.2.1]
    push_cast
    ring
  · rw [(hnth_form q).2.2.2.2, (hBform q).2.2.2.2.1]
    push_cast
    ring
