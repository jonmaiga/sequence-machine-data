import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(3*n)%4]` -/
theorem A047271.P2913980614479608941.correct : A047271.P2913980614479608941.Spec := by
  have hb0 : P4758711387469422698.a 0 = 0 := by
    unfold P4758711387469422698.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb1 : P4758711387469422698.a 1 = 3 := by
    unfold P4758711387469422698.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb2 : P4758711387469422698.a 2 = 5 := by
    unfold P4758711387469422698.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb3 : P4758711387469422698.a 3 = 6 := by
    unfold P4758711387469422698.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hbrec : ∀ n : ℕ, 4 ≤ n → P4758711387469422698.a n =
      P4758711387469422698.a (n - 1) + P4758711387469422698.a (n - 3) -
        P4758711387469422698.a (n - 4) := by
    intro n hn
    have hlen : ([0, 3, 5, 6] : List ℤ).length ≤ n := hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    unfold P4758711387469422698.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos h1, if_pos h3, if_pos h4]
  have hf0 : P2913980614479608941.f1 0 = 0 := by
    unfold P2913980614479608941.f1
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    norm_num
  have hf1 : P2913980614479608941.f1 1 = 3 := by
    unfold P2913980614479608941.f1
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    norm_num
  have hf2 : P2913980614479608941.f1 2 = 2 := by
    unfold P2913980614479608941.f1
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    norm_num
  have hf3 : P2913980614479608941.f1 3 = 1 := by
    unfold P2913980614479608941.f1
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    norm_num
  have ha_succ : ∀ n : ℕ, P2913980614479608941.a (n + 1) =
      P2913980614479608941.a n + P2913980614479608941.f1 (n + 1) := by
    intro n
    unfold P2913980614479608941.a
    simp only [SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ _ _
  have ha0 : P2913980614479608941.a 0 = 0 := by
    simp [P2913980614479608941.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha1 : P2913980614479608941.a 1 = 3 := by
    simp [P2913980614479608941.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha2 : P2913980614479608941.a 2 = 5 := by
    simp [P2913980614479608941.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha3 : P2913980614479608941.a 3 = 6 := by
    simp [P2913980614479608941.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hper : ∀ m : ℕ, 1 ≤ m →
      P2913980614479608941.f1 (m + 3) = P2913980614479608941.f1 m := by
    intro m hm
    have hne1 : (3 : ℤ) * ((m + 3 : ℕ) : ℤ) ≠ 0 := by
      have hpos : 0 < m + 3 := by omega
      have hposZ : (0 : ℤ) < ((m + 3 : ℕ) : ℤ) := by exact_mod_cast hpos
      omega
    have hne2 : (3 : ℤ) * (m : ℤ) ≠ 0 := by
      have hposZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      omega
    have he1 : ((3 : ℤ) * ((m + 3 : ℕ) : ℤ)).natAbs = 3 * (m + 3) := by
      have hcast : (3 : ℤ) * ((m + 3 : ℕ) : ℤ) = ((3 * (m + 3) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast]
      simp only [Int.natAbs_natCast]
    have he2 : ((3 : ℤ) * (m : ℤ)).natAbs = 3 * m := by
      have hcast : (3 : ℤ) * (m : ℤ) = ((3 * m : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast]
      simp only [Int.natAbs_natCast]
    have hmod : (3 * (m + 3) - 1) % 9 = (3 * m - 1) % 9 := by omega
    unfold P2913980614479608941.f1
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne1, if_neg hne2, he1, he2, hmod]
  have hA : ∀ n : ℕ, A047271 (n + 1) = P4758711387469422698.a n := by
    intro n
    simp only [A047271, Nat.add_sub_cancel]
  have key : ∀ n : ℕ, (P2913980614479608941.a n : ℤ) =
      P4758711387469422698.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [ha0, hb0]
          norm_num
        · rw [ha1, hb1]
          norm_num
        · rw [ha2, hb2]
          norm_num
        · rw [ha3, hb3]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        have hfn : P2913980614479608941.f1 n = P2913980614479608941.f1 (n - 3) := by
          have h := hper (n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at h
        have han : P2913980614479608941.a n =
            P2913980614479608941.a (n - 1) + P2913980614479608941.f1 n := by
          have h := ha_succ (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have han3 : P2913980614479608941.a (n - 3) =
            P2913980614479608941.a (n - 4) + P2913980614479608941.f1 (n - 3) := by
          have h := ha_succ (n - 4)
          rwa [show n - 4 + 1 = n - 3 by omega] at h
        have ih1 : (P2913980614479608941.a (n - 1) : ℤ) =
            P4758711387469422698.a (n - 1) := ih (n - 1) (by omega)
        have ih3 : (P2913980614479608941.a (n - 3) : ℤ) =
            P4758711387469422698.a (n - 3) := ih (n - 3) (by omega)
        have ih4 : (P2913980614479608941.a (n - 4) : ℤ) =
            P4758711387469422698.a (n - 4) := ih (n - 4) (by omega)
        have hanZ : (P2913980614479608941.a n : ℤ) =
            (P2913980614479608941.a (n - 1) : ℤ) +
              (P2913980614479608941.f1 n : ℤ) := by exact_mod_cast han
        have han3Z : (P2913980614479608941.a (n - 3) : ℤ) =
            (P2913980614479608941.a (n - 4) : ℤ) +
              (P2913980614479608941.f1 (n - 3) : ℤ) := by exact_mod_cast han3
        rw [hbrec n hn4, ← ih1, ← ih3, ← ih4, hanZ, han3Z, hfn]
        ring
  intro n
  rw [key n, hA n]
