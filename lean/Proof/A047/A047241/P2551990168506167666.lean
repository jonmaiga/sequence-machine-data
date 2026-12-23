import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[-(xor(1, -n)/3)]` -/
theorem A047241.P2551990168506167666.correct : A047241.P2551990168506167666.Spec := by
  show ∀ n, (P2551990168506167666.a n : ℤ) = A047241 (n + 1)
  intro n
  have hb0 : P5476610723129142598.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
    simpa [P5476610723129142598.a] using h
  have hb_rec : ∀ m : ℕ, 1 ≤ m →
      P5476610723129142598.a m = 6 * ((m : ℤ) + 1) -
        P5476610723129142598.a (m - 1) - 8 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := m) (by simpa using hm)
    have hlt : m - 1 < m := by omega
    simpa [P5476610723129142598.a, hlt] using h
  have hb_pair : ∀ k : ℕ,
      P5476610723129142598.a (2 * k) = 6 * (k : ℤ) + 1 ∧
      P5476610723129142598.a (2 * k + 1) = 6 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · have h := hb_rec 1 (by norm_num)
        simp [hb0] at h
        simpa using h
    | succ k ih =>
      have heven : P5476610723129142598.a (2 * (k + 1)) =
          6 * (((k + 1 : ℕ)) : ℤ) + 1 := by
        have h := hb_rec (2 * (k + 1)) (by omega)
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub, ih.2] at h
        omega
      have hodd : P5476610723129142598.a (2 * (k + 1) + 1) =
          6 * (((k + 1 : ℕ)) : ℤ) + 3 := by
        have h := hb_rec (2 * (k + 1) + 1) (by omega)
        have hsub : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [hsub, heven] at h
        omega
      exact ⟨heven, hodd⟩
  have hRHSgen : A047241 (n + 1) = P5476610723129142598.a n := by
    simp [A047241]
  have hx_neg : ∀ m : ℕ, Int.xor 1 (Int.negSucc m) = Int.negSucc (m ^^^ 1) := by
    intro m
    have h : Int.xor 1 (Int.negSucc m) = Int.negSucc (1 ^^^ m) := by
      simp [Int.xor]
    rw [h, Nat.xor_comm]
  have hxe : ∀ k : ℕ, (2 * k) ^^^ 1 = 2 * k + 1 := by
    intro k
    first
      | omega
      | exact Nat.xor_one_of_even ⟨k, by ring⟩
      | simp
  have hxo : ∀ k : ℕ, (2 * k + 1) ^^^ 1 = 2 * k := by
    intro k
    first
      | omega
      | exact Nat.xor_one_of_odd ⟨k, rfl⟩
      | simp
  have hf_even : ∀ k : ℕ,
      P2551990168506167666.f1 (2 * k) = (2 * (k : ℚ) - 1) / 3 := by
    intro k
    cases k with
    | zero =>
      simp only [P2551990168506167666.f1, SequenceMachineLib.memo_apply]
      first
        | decide
        | norm_num [Int.xor]
        | rfl
        | simp [Int.xor]
    | succ k =>
      have hneg : (-(((2 * (k + 1) : ℕ) : ℤ))) = Int.negSucc (2 * k + 1) := by
        omega
      have hx : Int.xor 1 (-(((2 * (k + 1) : ℕ) : ℤ))) =
          Int.negSucc (2 * k) := by
        rw [hneg, hx_neg (2 * k + 1), hxo k]
      have hval : (Int.negSucc (2 * k) : ℤ) = -(((2 * k + 1 : ℕ) : ℤ)) := by
        omega
      show P2551990168506167666.f1 (2 * (k + 1)) =
        (2 * (((k + 1 : ℕ)) : ℚ) - 1) / 3
      simp only [P2551990168506167666.f1, SequenceMachineLib.memo_apply]
      rw [hx, hval]
      push_cast
      ring
  have hf_odd : ∀ k : ℕ,
      P2551990168506167666.f1 (2 * k + 1) = (2 * (k : ℚ) + 2) / 3 := by
    intro k
    have hneg : (-(((2 * k + 1 : ℕ) : ℤ))) = Int.negSucc (2 * k) := by
      omega
    have hx : Int.xor 1 (-(((2 * k + 1 : ℕ) : ℤ))) =
        Int.negSucc (2 * k + 1) := by
      rw [hneg, hx_neg (2 * k), hxe k]
    have hval : (Int.negSucc (2 * k + 1) : ℤ) =
        -(((2 * k + 2 : ℕ) : ℤ)) := by
      omega
    simp only [P2551990168506167666.f1, SequenceMachineLib.memo_apply]
    rw [hx, hval]
    push_cast
    ring
  have hnth_of : ∀ j0 : ℕ, (n : ℚ) < P2551990168506167666.f1 j0 →
      (∀ j : ℕ, j < j0 → ¬ (n : ℚ) < P2551990168506167666.f1 j) →
      P2551990168506167666.a n = j0 := by
    intro j0 hp hbefore
    have hcount : Nat.count
        (fun j : ℕ => (n : ℚ) < P2551990168506167666.f1 j) j0 = 0 := by
      rw [Nat.count_eq_card_filter_range]
      have hfilt : Finset.filter
          (fun j : ℕ => (n : ℚ) < P2551990168506167666.f1 j)
          (Finset.range j0) = ∅ := by
        ext j
        constructor
        · intro hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact absurd hj.2 (hbefore j hj.1)
        · intro hj
          simp at hj
      rw [hfilt]
      simp
    have hnth : Nat.nth
        (fun j : ℕ => (n : ℚ) < P2551990168506167666.f1 j) 0 = j0 := by
      have h := Nat.nth_count
        (p := fun j : ℕ => (n : ℚ) < P2551990168506167666.f1 j) hp
      rw [hcount] at h
      exact h
    simp only [P2551990168506167666.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : n = 2 * k := by omega
    have hp : (n : ℚ) < P2551990168506167666.f1 (6 * k + 1) := by
      have hform : 6 * k + 1 = 2 * (3 * k) + 1 := by ring
      rw [hform, hf_odd (3 * k)]
      have hnat : 3 * n < 2 * (3 * k) + 2 := by omega
      have hq : ((3 * n : ℕ) : ℚ) < ((2 * (3 * k) + 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    have hbefore : ∀ j : ℕ, j < 6 * k + 1 →
        ¬ (n : ℚ) < P2551990168506167666.f1 j := by
      intro j hj hlt
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hj2 : j = 2 * t := by omega
        rw [hj2, hf_even t] at hlt
        have h1 : (((3 * (n : ℤ)) : ℤ) : ℚ) <
            (((2 * (t : ℤ) - 1) : ℤ) : ℚ) := by
          push_cast
          linarith
        have h2 : 3 * (n : ℤ) < 2 * (t : ℤ) - 1 := by
          exact_mod_cast h1
        omega
      · rw [ht, hf_odd t] at hlt
        have h1 : (((3 * (n : ℤ)) : ℤ) : ℚ) <
            (((2 * (t : ℤ) + 2) : ℤ) : ℚ) := by
          push_cast
          linarith
        have h2 : 3 * (n : ℤ) < 2 * (t : ℤ) + 2 := by
          exact_mod_cast h1
        omega
    have ha : P2551990168506167666.a n = 6 * k + 1 :=
      hnth_of _ hp hbefore
    rw [ha, hRHSgen, hk2, (hb_pair k).1]
    push_cast
    ring
  · have hp : (n : ℚ) < P2551990168506167666.f1 (6 * k + 3) := by
      have hform : 6 * k + 3 = 2 * (3 * k + 1) + 1 := by ring
      rw [hform, hf_odd (3 * k + 1)]
      have hnat : 3 * n < 2 * (3 * k + 1) + 2 := by omega
      have hq : ((3 * n : ℕ) : ℚ) < ((2 * (3 * k + 1) + 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    have hbefore : ∀ j : ℕ, j < 6 * k + 3 →
        ¬ (n : ℚ) < P2551990168506167666.f1 j := by
      intro j hj hlt
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hj2 : j = 2 * t := by omega
        rw [hj2, hf_even t] at hlt
        have h1 : (((3 * (n : ℤ)) : ℤ) : ℚ) <
            (((2 * (t : ℤ) - 1) : ℤ) : ℚ) := by
          push_cast
          linarith
        have h2 : 3 * (n : ℤ) < 2 * (t : ℤ) - 1 := by
          exact_mod_cast h1
        omega
      · rw [ht, hf_odd t] at hlt
        have h1 : (((3 * (n : ℤ)) : ℤ) : ℚ) <
            (((2 * (t : ℤ) + 2) : ℤ) : ℚ) := by
          push_cast
          linarith
        have h2 : 3 * (n : ℤ) < 2 * (t : ℤ) + 2 := by
          exact_mod_cast h1
        omega
    have ha : P2551990168506167666.a n = 6 * k + 3 :=
      hnth_of _ hp hbefore
    rw [ha, hRHSgen, hk, (hb_pair k).2]
    push_cast
    ring
